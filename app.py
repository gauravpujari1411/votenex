import os, re, json, time, hashlib, secrets, sqlite3, smtplib, random
from datetime import datetime
from email.message import EmailMessage
from functools import wraps
from flask import Flask, g, jsonify, request, session, send_from_directory
from werkzeug.security import generate_password_hash, check_password_hash

DB_PATH = os.environ.get('DB_PATH', 'votenex.db')
DEMO = os.environ.get('DEMO_MODE', '1') == '1'  # DEMO: OTP is also shown on screen. Set DEMO_MODE=0 + SMTP_* for real email OTP.
IDLE, ADMIN_TTL = 180, 3600
PRI = ['sports', 'tech', 'welfare', 'events', 'green']
DEFAULTS = dict(name='VoteNex', logo='✓', heading='Your vote.\nYour voice.',
                description='Welcome to VoteNex, a smart voting-system demo. Sign in, review the candidates and cast a verifiable vote through a simple voter portal.',
                hints=DEMO)

app = Flask(__name__)
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE='Lax',
                  SESSION_COOKIE_SECURE=os.environ.get('COOKIE_SECURE') == '1')
OTPS, A2, FAILS = {}, {}, {}  # in-memory (run gunicorn with -w 1)

SCHEMA = '''
CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS voters(voter_id TEXT PRIMARY KEY, name TEXT, email TEXT DEFAULT '', verified INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS candidates(id TEXT PRIMARY KEY, name TEXT, role TEXT, symbol TEXT, about TEXT, photo TEXT, manifesto TEXT, priorities TEXT, pos INTEGER);
CREATE TABLE IF NOT EXISTS elections(id TEXT PRIMARY KEY, title TEXT, start_at TEXT, end_at TEXT, status TEXT);
CREATE TABLE IF NOT EXISTS ballots(block_no INTEGER PRIMARY KEY, ts INTEGER, election_id TEXT, candidate_id TEXT, prev_hash TEXT, hash TEXT);
CREATE TABLE IF NOT EXISTS voted(election_id TEXT, vhash TEXT, PRIMARY KEY(election_id, vhash));
CREATE TABLE IF NOT EXISTS admins(username TEXT PRIMARY KEY, password_hash TEXT);
CREATE TABLE IF NOT EXISTS history(id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT, date INTEGER, votes INTEGER, turnout INTEGER, winner TEXT, head TEXT);
CREATE TABLE IF NOT EXISTS activity(id INTEGER PRIMARY KEY AUTOINCREMENT, action TEXT, time INTEGER);
'''


# ---------- helpers ----------
def db():
    if 'db' not in g:
        g.db = sqlite3.connect(DB_PATH, isolation_level=None, timeout=10)
        g.db.row_factory = sqlite3.Row
    return g.db


@app.teardown_appcontext
def _close(_):
    d = g.pop('db', None)
    if d:
        d.close()


def q(sql, *a): return db().execute(sql, a).fetchall()
def q1(sql, *a): return db().execute(sql, a).fetchone()
def x(sql, *a): return db().execute(sql, a)
def kv(k, d=None):
    r = q1('SELECT v FROM kv WHERE k=?', k)
    return r['v'] if r else d
def setkv(k, v): x('INSERT OR REPLACE INTO kv VALUES(?,?)', k, str(v))
def H(s): return hashlib.sha256(s.encode()).hexdigest()
def now_ms(): return int(time.time() * 1000)
def norm_id(v): return re.sub(r'[\s-]+', '', str(v or '').strip().upper())
def norm_name(v): return re.sub(r'\s+', ' ', str(v or '').strip()).lower()
def body(): return request.get_json(silent=True) or {}
def sid(): return session.setdefault('sid', secrets.token_hex(8))
def err(msg, code=400, **k): return jsonify(error=msg, **k), code
def bhash(i, ts, eid, cid, prev): return H('|'.join(map(str, [i, ts, eid, cid, prev, kv('salt')])))
def code_of(h): return '-'.join(h[:16].upper()[i:i + 4] for i in range(0, 16, 4))
def vhash(vid, eid): return H('%s|%s|%s' % (eid, vid, kv('salt')))
def has_voted(vid, eid): return bool(q1('SELECT 1 FROM voted WHERE election_id=? AND vhash=?', eid, vhash(vid, eid)))


def ts_of(s):
    try:
        return int(datetime.fromisoformat(s.replace('Z', '+00:00')).timestamp() * 1000) if s else 0
    except ValueError:
        return 0


def log(a):
    x('INSERT INTO activity(action,time) VALUES(?,?)', a, now_ms())
    x('DELETE FROM activity WHERE id NOT IN (SELECT id FROM activity ORDER BY id DESC LIMIT 40)')


def settings(): return {**DEFAULTS, **json.loads(kv('settings', '{}'))}


def cands():
    return [dict(id=r['id'], name=r['name'], role=r['role'], symbol=r['symbol'], about=r['about'], photo=r['photo'],
                 manifesto=r['manifesto'], priorities=json.loads(r['priorities'])) for r in q('SELECT * FROM candidates ORDER BY pos')]


def cur_election():
    return q1('SELECT * FROM elections WHERE id=?', kv('active')) or q1('SELECT * FROM elections ORDER BY rowid LIMIT 1')


def edict(e): return dict(id=e['id'], title=e['title'], start=e['start_at'], end=e['end_at'], status=e['status'])


def phase(e):
    n, st, en = now_ms(), ts_of(e['start_at']), ts_of(e['end_at'])
    if e['status'] == 'Archived' or kv('open') != '1': return 'closed', 0
    if st and n < st: return 'scheduled', st
    if en and n > en: return 'closed', 0
    return 'open', en


def check(rows):
    prev = None
    for r in rows:
        if bhash(r['block_no'], r['ts'], r['election_id'], r['candidate_id'], r['prev_hash']) != r['hash']:
            return dict(ok=False, at=r['block_no'], why='Block contents no longer match its hash')
        if prev is not None and r['prev_hash'] != prev:
            return dict(ok=False, at=r['block_no'], why='Link to the previous block is broken')
        prev = r['hash']
    return dict(ok=True)


def chain(): return check(q('SELECT * FROM ballots ORDER BY block_no'))


def tally(eid):
    c = {r['candidate_id']: r['n'] for r in q('SELECT candidate_id, COUNT(*) n FROM ballots WHERE block_no>0 AND election_id=? GROUP BY candidate_id', eid)}
    return sorted(((r['name'], c.get(r['id'], 0)) for r in q('SELECT id,name FROM candidates')), key=lambda t: -t[1])


def head(): return q1('SELECT hash FROM ballots ORDER BY block_no DESC LIMIT 1')['hash']
def verified_n(): return q1('SELECT COUNT(*) n FROM voters WHERE verified=1')['n']


def voter_session():
    vid = session.get('vid')
    if not vid: return None
    if time.time() - session.get('t', 0) > IDLE:
        session.pop('vid', None)
        return None
    v = q1('SELECT * FROM voters WHERE voter_id=?', vid)
    if not v or not v['verified']:
        session.pop('vid', None)
        return None
    return v


def is_admin(): return bool(session.get('admin')) and time.time() - session.get('at', 0) < ADMIN_TTL


def admin_required(f):
    @wraps(f)
    def w(*a, **k):
        return f(*a, **k) if is_admin() else err('Admin login required.', 401)
    return w


def send_otp(email, code):
    host = os.environ.get('SMTP_HOST')
    if not (host and email): return False
    try:
        m = EmailMessage()
        m['Subject'], m['To'] = 'Your VoteNex one-time code', email
        m['From'] = os.environ.get('SMTP_FROM', os.environ.get('SMTP_USER', ''))
        m.set_content('Your VoteNex one-time code is %s. It expires in 2 minutes.' % code)
        with smtplib.SMTP(host, int(os.environ.get('SMTP_PORT', '587')), timeout=10) as s:
            s.starttls()
            s.login(os.environ['SMTP_USER'], os.environ['SMTP_PASS'])
            s.send_message(m)
        return True
    except Exception:
        return False


# ---------- init / seed ----------
def seed():
    if not q1('SELECT 1 FROM ballots'):
        t = now_ms()
        x('INSERT INTO ballots VALUES(0,?,?,?,?,?)', t, 'genesis', 'GENESIS', '0' * 64, bhash(0, t, 'genesis', 'GENESIS', '0' * 64))
    if not q1('SELECT 1 FROM candidates'):
        for i, (n, a, p) in enumerate([
            ('Aarav Sharma', 'Focused on student development and campus activities.', [3, 3, 4, 4, 2]),
            ('Priya Patil', 'Committed to student welfare and inclusive events.', [2, 2, 5, 5, 4]),
            ('Rohan Deshmukh', 'Promoting innovation, sports and technical learning.', [5, 5, 2, 3, 3])]):
            x('INSERT INTO candidates VALUES(?,?,?,?,?,?,?,?,?)', 'c%d' % (i + 1), n, 'Candidate for President',
              ''.join(w[0] for w in n.split()), a, '', '', json.dumps(dict(zip(PRI, p))), i + 1)
    if DEMO and not q1('SELECT 1 FROM voters'):
        for n, i in [('Riya Kulkarni', 'VOTER1001'), ('Omkar Jadhav', 'VOTER1002'), ('Sneha More', 'VOTER1003'),
                     ('Kunal Pawar', 'VOTER1004'), ('Isha Joshi', 'VOTER1005')]:
            x('INSERT INTO voters VALUES(?,?,?,1)', i, n, '')
    if not q1('SELECT 1 FROM elections'):
        x("INSERT INTO elections VALUES('el-default','Student Council Election 2026','','','Active')")
    if not q1('SELECT 1 FROM admins'):
        x('INSERT INTO admins VALUES(?,?)', os.environ.get('ADMIN_USER', 'gauravpujari@1411'),
          generate_password_hash(os.environ.get('ADMIN_PASS', '1234')))
    for k, v in (('open', '1'), ('public', '0'), ('twofactor', '0'), ('active', 'el-default')):
        if kv(k) is None: setkv(k, v)


def init_db():
    db().executescript(SCHEMA)
    if kv('salt') is None:
        setkv('salt', secrets.token_hex(16))
    if kv('secret') is None:
        setkv('secret', secrets.token_hex(32))
    seed()


with app.app_context():
    init_db()
    app.secret_key = os.environ.get('SECRET_KEY') or kv('secret')


@app.after_request
def headers(r):
    r.headers['X-Content-Type-Options'] = 'nosniff'
    r.headers['X-Frame-Options'] = 'DENY'
    if request.path.startswith('/api/'): r.headers['Cache-Control'] = 'no-store'
    return r


@app.get('/')
def index(): return send_from_directory('static', 'index.html')


# ---------- public API ----------
@app.get('/api/state')
def state():
    e = cur_election(); eid = e['id']; p, at = phase(e); v = voter_session()
    last = [dict(i=r['block_no'], hash=r['hash']) for r in reversed(q('SELECT block_no,hash FROM ballots ORDER BY block_no DESC LIMIT 4'))]
    out = dict(now=now_ms(), settings=settings(), candidates=cands(), election=edict(e), open=kv('open') == '1',
               publicResults=kv('public') == '1', total=q1("SELECT COUNT(*) n FROM ballots WHERE block_no>0 AND election_id=?", eid)['n'],
               blocks=q1('SELECT COUNT(*) n FROM ballots')['n'], last=last, head=last[-1]['hash'], chain=chain(),
               verified=verified_n(), counts=None, times=None, admin=is_admin(), session=None, hint=None)
    if out['admin'] or out['publicResults'] or p == 'closed':
        out['counts'] = {r['candidate_id']: r['n'] for r in q('SELECT candidate_id, COUNT(*) n FROM ballots WHERE block_no>0 AND election_id=? GROUP BY candidate_id', eid)}
        out['times'] = [r['ts'] for r in q('SELECT ts FROM ballots WHERE block_no>0 AND election_id=? ORDER BY ts', eid)]
    if v:
        out['session'] = dict(name=v['name'], id=v['voter_id'], voted=has_voted(v['voter_id'], eid))
    if DEMO and out['settings'].get('hints'):
        for r in q('SELECT * FROM voters WHERE verified=1 ORDER BY rowid'):
            if not has_voted(r['voter_id'], eid):
                out['hint'] = dict(name=r['name'], id=r['voter_id']); break
    return jsonify(out)


@app.post('/api/login')
def login():
    d = body(); name, vid = norm_name(d.get('name')), norm_id(d.get('id'))
    if not name or not vid: return err('Please enter both your full name and Voter ID.', level='warn')
    f = FAILS.setdefault(vid, dict(n=0, until=0))
    if f['until'] > time.time(): return err('Too many attempts. Try again in %d seconds.' % (f['until'] - time.time() + 1))

    def bad(m):
        f['n'] += 1
        if f['n'] >= 3:
            f.update(n=0, until=time.time() + 30); m += ' Locked for 30 seconds.'
        return err(m, 401)
    v = q1('SELECT * FROM voters WHERE voter_id=?', vid)
    if not v: return bad('This Voter ID is not registered.')
    if norm_name(v['name']) != name: return bad('The name does not match this Voter ID.')
    if not v['verified']: return err('Your account is still pending verification. Ask the administrator to verify it.', 403, level='warn')
    otp = str(secrets.randbelow(900000) + 100000)
    sent = send_otp(v['email'], otp)
    if not sent and not DEMO: return err('Could not send the code. Contact the administrator.', 503)
    OTPS[sid()] = dict(vid=vid, h=H(otp + kv('salt')), exp=time.time() + 120, tries=0)
    return jsonify(ok=True, otp=otp if DEMO else None)


@app.post('/api/verify-otp')
def verify_otp():
    o = OTPS.get(sid())
    if not o: return err('Please sign in again.')
    if time.time() > o['exp']:
        OTPS.pop(sid(), None); return err('Code expired. Please sign in again.')
    if secrets.compare_digest(H(str(body().get('code', '')).strip() + kv('salt')), o['h']):
        OTPS.pop(sid(), None); session['vid'] = o['vid']; session['t'] = time.time()
        return jsonify(ok=True)
    o['tries'] += 1
    if o['tries'] >= 3:
        OTPS.pop(sid(), None); return err('Too many wrong codes. Please start again.', 429, locked=True)
    return err('Incorrect code. %d attempt%s left.' % (3 - o['tries'], '' if 3 - o['tries'] == 1 else 's'), 401)


@app.post('/api/logout')
def logout():
    session.pop('vid', None); return jsonify(ok=True)


@app.post('/api/ping')
def ping():
    if voter_session(): session['t'] = time.time()
    return jsonify(ok=True)


def cast(v, cid):
    c = db(); c.execute('BEGIN IMMEDIATE')
    try:
        e = cur_election()
        msg = None
        if phase(e)[0] != 'open': msg = 'Voting is not open right now.'
        elif not q1('SELECT 1 FROM candidates WHERE id=?', cid): msg = 'Unknown candidate.'
        elif has_voted(v['voter_id'], e['id']): msg = 'This voter ID has already voted.'
        if msg:
            c.execute('ROLLBACK'); return None, msg
        prev = q1('SELECT * FROM ballots ORDER BY block_no DESC LIMIT 1')
        i, t = prev['block_no'] + 1, now_ms(); h = bhash(i, t, e['id'], cid, prev['hash'])
        x('INSERT INTO ballots VALUES(?,?,?,?,?,?)', i, t, e['id'], cid, prev['hash'], h)
        x('INSERT INTO voted VALUES(?,?)', e['id'], vhash(v['voter_id'], e['id']))
        c.execute('COMMIT')
        return dict(code=code_of(h), hash=h, prev=prev['hash'], i=i, ts=t, title=e['title']), None
    except Exception:
        c.execute('ROLLBACK'); raise


@app.post('/api/vote')
def vote():
    v = voter_session()
    if not v: return err('Please sign in first.', 401)
    r, msg = cast(v, body().get('cid'))
    if msg: return err(msg, 409)
    session['t'] = time.time()
    return jsonify(receipt=r)


@app.get('/api/verify/<code>')
def verify(code):
    raw = re.sub(r'[^A-F0-9]', '', code.upper())[:16]
    r = len(raw) == 16 and q1('SELECT block_no,ts FROM ballots WHERE block_no>0 AND upper(substr(hash,1,16))=?', raw)
    return jsonify(found=bool(r), i=r['block_no'] if r else None, ts=r['ts'] if r else None, chain=chain())


# ---------- admin API ----------
def admin_in(u):
    session['admin'] = u; session['at'] = time.time(); log('Admin logged in')
    return jsonify(ok=True)


@app.post('/api/admin/login')
def admin_login():
    d = body(); f = FAILS.setdefault('a' + str(request.remote_addr), dict(n=0, until=0))
    if f['until'] > time.time(): return err('Locked. Try again in %d seconds.' % (f['until'] - time.time() + 1), 429)
    a = q1('SELECT * FROM admins WHERE lower(username)=?', str(d.get('username', '')).strip().lower())
    if a and check_password_hash(a['password_hash'], str(d.get('password', ''))):
        f['n'] = 0
        if kv('twofactor') == '1':  # demo 2FA: code is returned so it can be shown on screen
            c = str(secrets.randbelow(900000) + 100000); A2[sid()] = (c, a['username'])
            return jsonify(twofactor=True, code=c)
        return admin_in(a['username'])
    f['n'] += 1
    if f['n'] >= 3:
        f.update(n=0, until=time.time() + 30); return err('Too many failed attempts. Locked for 30 seconds.', 429)
    return err('Invalid admin username or password.', 401)


@app.post('/api/admin/2fa')
def admin_2fa():
    p = A2.pop(sid(), None)
    if p and secrets.compare_digest(p[0], str(body().get('code', ''))): return admin_in(p[1])
    return err('Verification failed.', 401)


@app.post('/api/admin/logout')
def admin_logout():
    session.pop('admin', None); return jsonify(ok=True)


@app.get('/api/admin/state')
@admin_required
def admin_state():
    eid = cur_election()['id']; a = q1('SELECT * FROM admins LIMIT 1')
    return jsonify(
        voters=[dict(name=r['name'], id=r['voter_id'], email=r['email'], verified=bool(r['verified']), voted=has_voted(r['voter_id'], eid)) for r in q('SELECT * FROM voters ORDER BY rowid')],
        elections=[edict(e) for e in q('SELECT * FROM elections ORDER BY rowid')],
        history=[dict(r) for r in q('SELECT * FROM history ORDER BY id DESC')],
        activity=[dict(r) for r in q('SELECT action,time FROM activity ORDER BY id DESC')],
        twoFactor=kv('twofactor') == '1', defaultPw=check_password_hash(a['password_hash'], '1234'),
        ledger=[dict(i=r['block_no'], ts=r['ts'], eid=r['election_id'], hash=r['hash'], prev=r['prev_hash']) for r in reversed(q('SELECT * FROM ballots ORDER BY block_no DESC LIMIT 25'))])


@app.get('/api/admin/ledger')
@admin_required
def admin_ledger():
    return jsonify(blocks=[dict(i=r['block_no'], ts=r['ts'], eid=r['election_id'], cid=r['candidate_id'], prev=r['prev_hash'], hash=r['hash']) for r in q('SELECT * FROM ballots ORDER BY block_no')])


ACT = {}
def act(name):
    def d(f): ACT[name] = f; return f
    return d


@app.post('/api/admin/<name>')
@admin_required
def admin_act(name):
    f = ACT.get(name)
    if not f: return err('Unknown action.', 404)
    try:
        r = f(body())
    except (ValueError, TypeError):
        r = dict(error='Invalid input.')
    return jsonify(r), (400 if 'error' in r else 200)


@act('log')
def _(d): log(str(d.get('action', ''))[:120]); return {}


@act('set_open')
def _(d):
    e = cur_election()
    if d.get('open') and e['status'] == 'Archived': return dict(error='This election is archived. Create or activate another one.')
    setkv('open', '1' if d.get('open') else '0'); log(('Opened' if d.get('open') else 'Closed') + ' election: ' + e['title']); return {}


@act('set_public')
def _(d): setkv('public', '1' if d.get('value') else '0'); log(('Published' if d.get('value') else 'Hid') + ' live results'); return {}


@act('save_candidate')
def _(d):
    name = str(d.get('name', '')).strip()[:80]
    if not name: return dict(error='Enter the candidate name.')
    photo = str(d.get('photo', '')).strip()
    if photo and not re.match(r'(?i)^(https?://|data:image/)', photo): return dict(error='Photo URL must start with https://')
    pr = d.get('priorities') or {}
    pri = {k: min(5, max(1, int(pr.get(k, 3)))) for k in PRI}
    vals = (name, str(d.get('role', '')).strip()[:80] or 'Candidate', (str(d.get('symbol', '')).strip() or name[:2]).upper()[:5],
            str(d.get('about', '')).strip()[:300], photo[:200000], str(d.get('manifesto', '')).strip()[:3000], json.dumps(pri))
    cid = d.get('id')
    if cid and q1('SELECT 1 FROM candidates WHERE id=?', cid):
        x('UPDATE candidates SET name=?,role=?,symbol=?,about=?,photo=?,manifesto=?,priorities=? WHERE id=?', *vals, cid)
    else:
        x('INSERT INTO candidates VALUES(?,?,?,?,?,?,?,?,(SELECT COALESCE(MAX(pos),0)+1 FROM candidates))', 'c%d' % now_ms(), *vals)
    log('Saved candidate: ' + name); return {}


@act('delete_candidate')
def _(d):
    c = q1('SELECT * FROM candidates WHERE id=?', d.get('id'))
    if not c: return dict(error='Candidate not found.')
    if q1('SELECT 1 FROM ballots WHERE candidate_id=?', c['id']): return dict(error='This candidate has ballots in the ledger and cannot be deleted.')
    x('DELETE FROM candidates WHERE id=?', c['id']); log('Deleted candidate: ' + c['name']); return {}


@act('create_election')
def _(d):
    t, st, en = str(d.get('title', '')).strip()[:120], str(d.get('start', '')), str(d.get('end', ''))
    if not t: return dict(error='Enter an election title.')
    if st and en and ts_of(en) <= ts_of(st): return dict(error='End time must be after the start time.')
    x("INSERT INTO elections VALUES(?,?,?,?,'Scheduled')", 'el%d' % now_ms(), t, st, en); log('Created election: ' + t); return {}


@act('activate_election')
def _(d):
    e = q1('SELECT * FROM elections WHERE id=?', d.get('id'))
    if not e or e['status'] == 'Archived': return dict(error='Election cannot be activated.')
    x("UPDATE elections SET status='Paused' WHERE status='Active'"); x("UPDATE elections SET status='Active' WHERE id=?", e['id'])
    setkv('active', e['id']); setkv('open', '1'); log('Activated election: ' + e['title']); return {}


@act('finish_election')
def _(d):
    e = q1('SELECT * FROM elections WHERE id=?', d.get('id'))
    if not e: return dict(error='Election not found.')
    rows = tally(e['id']); total = sum(n for _, n in rows); v = verified_n()
    win = 'No votes' if not total else 'Tie' if len(rows) > 1 and rows[1][1] == rows[0][1] else rows[0][0]
    x('INSERT INTO history(title,date,votes,turnout,winner,head) VALUES(?,?,?,?,?,?)', e['title'], now_ms(), total, min(100, round(total / v * 100)) if v else 0, win, head())
    x("UPDATE elections SET status='Archived' WHERE id=?", e['id'])
    if e['id'] == kv('active'): setkv('open', '0')
    log('Archived election: ' + e['title']); return {}


def add_voter(name, vid, email, ver):
    name = re.sub(r'\s+', ' ', str(name).strip())[:80]; vid = norm_id(vid)
    if not name or not vid or q1('SELECT 1 FROM voters WHERE voter_id=?', vid): return False
    x('INSERT INTO voters VALUES(?,?,?,?)', vid, name, str(email or '').strip()[:120], 1 if ver else 0); return True


@act('add_voter')
def _(d):
    if not str(d.get('name', '')).strip() or not norm_id(d.get('id')): return dict(error='Enter voter name and ID.')
    if not add_voter(d['name'], d['id'], d.get('email'), False): return dict(error='Voter ID already exists.')
    log('Added voter ' + norm_id(d['id'])); return {}


@act('bulk_import')
def _(d):
    a = s = 0
    for line in str(d.get('text', '')).splitlines():
        p = [t.strip() for t in re.split(r'[,\t]', line)]
        if len(p) < 2 or not p[0] or not p[1]: continue
        if add_voter(p[0], p[1], p[2] if len(p) > 2 else '', d.get('verified')): a += 1
        else: s += 1
    log('Bulk imported %d voters' % a); return dict(added=a, skipped=s)


@act('verify_voter')
def _(d):
    v = q1('SELECT * FROM voters WHERE voter_id=?', d.get('id'))
    if not v: return dict(error='Voter not found.')
    nv = 0 if v['verified'] else 1
    x('UPDATE voters SET verified=? WHERE voter_id=?', nv, v['voter_id']); log(('Verified ' if nv else 'Unverified ') + v['voter_id']); return dict(verified=bool(nv))


@act('verify_all')
def _(d):
    n = q1('SELECT COUNT(*) n FROM voters WHERE verified=0')['n']
    x('UPDATE voters SET verified=1'); log('Verified %d pending voters' % n); return dict(n=n)


@act('remove_voter')
def _(d): x('DELETE FROM voters WHERE voter_id=?', d.get('id')); log('Removed voter ' + str(d.get('id'))); return {}


@act('audit')
def _(d): log('Ran ledger audit'); return dict(chain(), blocks=q1('SELECT COUNT(*) n FROM ballots')['n'])


@act('tamper')
def _(d):  # simulation on an in-memory copy; real data is untouched
    rows = [dict(r) for r in q('SELECT * FROM ballots ORDER BY block_no')]
    real = [r for r in rows if r['block_no'] > 0]
    if not real: return dict(empty=True)
    t = random.choice(real)
    other = q1('SELECT id FROM candidates WHERE id<>? LIMIT 1', t['candidate_id'])
    t['candidate_id'] = other['id'] if other else 'X'
    return dict(i=t['block_no'], **check(rows))


@act('toggle_2fa')
def _(d): setkv('twofactor', '1' if d.get('enable') else '0'); log(('Enabled' if d.get('enable') else 'Disabled') + ' demo two-factor'); return {}


@act('change_creds')
def _(d):
    u, p = str(d.get('username', '')).strip(), str(d.get('password', ''))
    if not u or not p: return dict(error='Enter both a new username and password.')
    if len(p) < 6: return dict(error='Use at least 6 characters for the password.')
    x('DELETE FROM admins'); x('INSERT INTO admins VALUES(?,?)', u, generate_password_hash(p))
    session['admin'] = u; log('Changed admin login'); return {}


@act('save_settings')
def _(d):
    s = dict(name=str(d.get('name', '')).strip()[:40] or 'VoteNex', logo=str(d.get('logo', '')).strip()[:5] or '✓',
             heading=str(d.get('heading', '')).strip()[:120] or DEFAULTS['heading'],
             description=str(d.get('description', '')).strip()[:400] or DEFAULTS['description'], hints=bool(d.get('hints')))
    setkv('settings', json.dumps(s)); log('Saved website settings'); return {}


@act('reset_votes')
def _(d):
    x('DELETE FROM ballots'); x('DELETE FROM voted'); x('DELETE FROM history'); seed(); log('Cleared votes and ledger'); return {}


@act('factory_reset')
def _(d):
    for t in ('ballots', 'voted', 'history', 'activity', 'candidates', 'voters', 'elections', 'admins', 'kv'): x('DELETE FROM ' + t)
    setkv('salt', secrets.token_hex(16)); setkv('secret', kv('secret') or secrets.token_hex(32)); seed(); session.clear(); return {}


if __name__ == '__main__':
    app.run(host=os.environ.get('HOST', '127.0.0.1'), port=int(os.environ.get('PORT', '5000')))
