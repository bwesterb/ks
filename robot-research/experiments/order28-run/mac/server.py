#!/usr/bin/env python3
"""server.py ADDRESS [PORT] : hands parts of the run of order 28 to other machines on the home network, and shows the status page.
Listens on ONE address, that of the home network, never on all of them.  /  is the status page; the rest needs the token.
How it goes together with run.sh, which knows nothing of this server:
 * parts are given out from the END of run.sh's own order, only parts without a record and without a job here;
 * a part that is given out or done elsewhere is held by the same kernel lock (lease/LAYER.I) that job.sh uses, so run.sh skips it.
   If this server stops, the locks are gone: run.sh may then do such a part again, which costs time and nothing else.
 * results go to remote/res, never into run/res.
A machine first gets a number of parts that are done here already and must find the same structures, split and candidates; later one part in EVERY is such
a check too.  One mismatch and the machine gets no more work (delete it from remote/blocked.json to try again).
A second client on the same machine (worker.py --cases) gets cases of the parts that ../split takes apart.  Its first four are cases decided here, where it
must need exactly as many conflicts; remote/cases.log says who did which case."""
import fcntl, glob, hashlib, hmac, json, os, random, re, resource, secrets, subprocess, sys, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
H = os.environ.get('KS_RUN_HOME') or os.path.expanduser('~/ks-results/order28'); RUN = H + '/run'; REM = H + '/remote'; RES = REM + '/res'; FILES = REM + '/files'
ADDR = sys.argv[1]; PORT = int(sys.argv[2]) if len(sys.argv) > 2 else 8028
assert ADDR not in ('', '0.0.0.0', '::')
LAYER, PARTS = '12+', 30000; EVERY, EXPIRE, TICK, MAXBODY = 40, int(os.environ.get('KS_EXPIRE', 900)), int(os.environ.get('KS_TICK', 15)), 64 << 20        # number of first checks: as many as the machine has workers, 6 to 24
os.makedirs(RES, exist_ok=True); os.makedirs(FILES, exist_ok=True); os.umask(0o077)
soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE); resource.setrlimit(resource.RLIMIT_NOFILE, (hard, hard))
if not os.path.exists(REM + '/token'): open(REM + '/token', 'w').write(secrets.token_urlsafe(18))
TOKEN = open(REM + '/token').read().strip(); LOCK = threading.RLock()
def load(f, d): return json.load(open(REM + '/' + f)) if os.path.exists(REM + '/' + f) else d
def save(f, d):
    with open(REM + '/' + f + '.new', 'w') as o: json.dump(d, o)
    os.replace(REM + '/' + f + '.new', REM + '/' + f)
W = load('workers.json', {}); BLOCK = load('blocked.json', {}); held = {}       # part -> lock file
jobs = load('jobs.json', {}); old = {}                                                             # id -> job; jobs whose machine went silent
conf = dict(re.findall(r'^(\w+)="?(.*?)"?$', open(RUN + '/conf.sh').read(), re.M))
line = next(l for l in open(RUN + '/layers.txt') if l.split()[0] == LAYER); args, extra = line.split(None, 2)[2].strip().split(' | ')
assert int(line.split()[1]) == PARTS
ARGS = [conf['N']] + conf['OPT'].split() + extra.split() + ['-l', 'LIBRARY'] + args.split()
def order():
    """run.sh's order: all parts, layer by layer, through the same shuf"""
    a = ''.join('%s %d\n' % (l.split()[0], i) for l in open(RUN + '/layers.txt') if l.strip() for i in range(int(l.split()[1])))
    r = subprocess.run(['bash', '-c', 'shuf --random-source=<(yes 28)'], input=a, capture_output=True, text=True, check=True).stdout.split('\n')
    return [int(x.split()[1]) for x in r if x.startswith(LAYER + ' ')]
BACK = order()[::-1]; ptr = 0
def lock(i):
    f = open('%s/lease/%s.%d' % (RUN, LAYER, i), 'a')
    try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); held[i] = f; return True
    except OSError: f.close(); return False
def unlock(i):
    if i in held: held.pop(i).close()
def local(i): return os.path.exists('%s/res/%s.%d.rec' % (RUN, LAYER, i))
def remote(i): return os.path.exists('%s/%s.%d.rec' % (RES, LAYER, i))
for i in range(PARTS):
    if remote(i): lock(i)
for j in jobs.values():                                      # given out before a restart of this server: goes on
    j['beat'] = time.time()
    if not j['check']: lock(j['part'])
def digest(err, out, i):
    """what must agree between two machines; None if the output is not that of a finished part"""
    e = err.splitlines(); last = e[-1] if e else ''; c = sorted(l for l in out.splitlines()); g = lambda k: re.search(r'(?:^| )%s=(\d+)(?: |$)' % k, last)
    lib = re.findall(r'^LIB (.*)$', err, re.M); sp = re.findall(r'^SPLIT (.*)$', err, re.M); s, n, hd = g('structures'), g('candidates'), g('hard')
    if not last.startswith('n=%s part=%d/%d ' % (conf['N'], i, PARTS)) or 'TERMINATED' in err or not (s and n and hd) or len(lib) != 1 or len(sp) != 1: return None
    if hd[1] != '0' or int(n[1]) != len(c) or any(not re.fullmatch(r'CAND [?-~]+', l) for l in c): return None
    return {'structures': int(s[1]), 'candidates': c, 'lib': lib[0], 'split': sp[0], 'T': sorted(re.findall(r'^(T\d+ n=\d+)', err, re.M))}
def mine(i): p = '%s/res/%s.%d.' % (RUN, LAYER, i); return digest(open(p + 'err').read(), open(p + 'out').read(), i)
def here(i): return sum(60 * int(a) + float(b) for a, b in re.findall(r'(\d+)m([\d.]+)s', re.search(r'^cpu=(.*)$', open('%s/res/%s.%d.rec' % (RUN, LAYER, i)).read(), re.M)[1]))
def checkpart(n):
    """parts done here, not too long; the first check is one with candidates"""
    ok = []
    for f in glob.glob('%s/res/%s.*.rec' % (RUN, LAYER)):
        t = open(f).read(); w = int(re.search(r'^wall=(\d+)', t, re.M)[1]); c = int(re.search(r'^candidates=(\d+)', t, re.M)[1])
        if w <= 90 and (n or 0 < c): ok.append(int(f.split('.')[-2]))
    return random.choice(ok)
def benchset():
    b = load('bench.json', None)
    if not b: b = [checkpart(k) for k in range(24)]; save('bench.json', b)
    return b
def newjob(w, d):
    global ptr
    n = d.get('workers'); CHECKS = min(24, max(6, n if isinstance(n, int) else 6))
    me = W.setdefault(w, {'checked': 0, 'done': 0, 'structures': 0, 'candidates': 0, 'first': time.time()}); me['seen'] = time.time()
    if isinstance(d.get('bench'), int):                      # a fixed list of finished parts: only for measuring, never counted
        if not 0 <= d['bench'] < 24: return {'stop': 'no such part'}
        i = benchset()[d['bench']]; k = secrets.token_hex(8); jobs[k] = {'w': w, 'part': i, 'check': True, 'bench': True, 't': time.time(), 'beat': time.time()}
        return {'id': k, 'part': i, 'args': ARGS + ['-p', '%d/%d' % (i, PARTS)], 'limit': 3600}
    if me.get('session') != d.get('session'):                # the worker was started again: what it had before is lost
        for k in [k for k, j in jobs.items() if j['w'] == w and not j.get('bench')]: drop(k)
        me['session'] = str(d.get('session'))[:40]
    if w in BLOCK: return {'stop': 'blocked: ' + BLOCK[w]}
    me['given'] = me.get('given', 0) + 1; pend = sum(j['w'] == w and j['check'] and not j.get('bench') for j in jobs.values())
    if me['checked'] < CHECKS and me['checked'] + pend >= CHECKS: me['given'] -= 1; return {'wait': 20}
    chk = me['checked'] < CHECKS or me['given'] % EVERY == 0
    if chk: i = checkpart(me['checked'] + pend)
    else:
        while ptr < len(BACK):
            i = BACK[ptr]; ptr += 1
            if not local(i) and not remote(i) and not slow(i) and i not in held and lock(i):
                if local(i): unlock(i); continue
                break
        else: return {'stop': 'no work left'}
    k = secrets.token_hex(8); jobs[k] = {'w': w, 'part': i, 'check': chk, 't': time.time(), 'beat': time.time()}; save('jobs.json', jobs)
    return {'id': k, 'part': i, 'args': ARGS + ['-p', '%d/%d' % (i, PARTS)], 'limit': 7200}      # as in run/conf.sh
def tries(i): return '%s/res/%s.%d.tries' % (RUN, LAYER, i)
def slow(i): return os.path.exists(tries(i)) and 'result=timeout' in open(tries(i)).read()        # these are for ../split
def tooslow(w, i, wall):
    """the same note as job.sh leaves when a part is over the limit: run.sh then leaves the part alone, and ../split takes it apart"""
    if not slow(i):
        with open(tries(i), 'a') as o: o.write('%s rung=0 limit=7200 result=timeout wall=%d host=%s (note by server.py)\n' % (time.strftime('%FT%T%z'), wall, w))
def drop(k, late=False):
    """the part can be given out again; late: a result that still comes is welcome as long as nobody else has the part"""
    j = jobs.pop(k)
    if not j['check'] and not remote(j['part']): unlock(j['part']); slow(j['part']) or BACK.append(j['part'])
    if late and not j.get('bench'): old[k] = j
    while len(old) > 1000: old.pop(next(iter(old)))
    save('jobs.json', jobs); return j
def result(w, d):
    k = d.get('id')
    if k in old and old[k]['w'] == w:                        # the machine slept or was cut off
        j = old.pop(k); i = j['part']
        if j['check']: jobs[k] = j
        elif not local(i) and not remote(i) and i not in held and lock(i):
            if local(i): unlock(i)
            else: jobs[k] = j
    j = jobs.get(k)
    if not j or j['w'] != w: return {'ok': False, 'why': 'too late: this part was given to another machine'}
    i = j['part']; me = W[w]; me['seen'] = time.time(); err, out = str(d.get('err', '')), str(d.get('out', ''))
    g = digest(err, out, i) if d.get('rc') == 0 else None
    if j.get('bench'): drop(k); return {'ok': g is not None and g == mine(i), 'why': 'differs from the result here', 'here': here(i)}
    if g is None and d.get('rc') == -9 and not j['check'] and time.time() - j['t'] > 7000:
        tooslow(w, i, int(time.time() - j['t'])); drop(k); return {'ok': False, 'why': 'over the time limit: will be taken apart'}
    if g is None:
        me['failed'] = me.get('failed', 0) + 1; drop(k); open(REM + '/failed.log', 'a').write('%s %s part %d rc %s: %s\n' % (time.ctime(), w, i, str(d.get('rc'))[:9], ascii(err[-200:])))
        if me['failed'] >= 5 and me['failed'] > me['done']: BLOCK[w] = 'too many failures'; save('blocked.json', BLOCK)
        return {'ok': False, 'why': 'not a finished part'}
    if j['check']:
        drop(k); r = mine(i)
        if g != r:
            BLOCK[w] = 'part %d differs from the result here' % i; save('blocked.json', BLOCK); open(REM + '/mismatch.%s.%d' % (w, i), 'w').write(json.dumps([r, g, err]))
            for q in [q for q, x in jobs.items() if x['w'] == w]: drop(q)
            return {'ok': False, 'why': BLOCK[w]}
        me['checked'] += 1; me['cpu'] = me.get('cpu', 0) + float(d.get('cpu', 0)); me['here'] = me.get('here', 0) + here(i); return {'ok': True, 'here': here(i)}
    ref = next((digest(open(f[:-3] + 'err').read(), open(f[:-3] + 'out').read(), int(f.split('.')[-2])) for f in glob.iglob('%s/res/%s.*.rec' % (RUN, LAYER))), None)
    if not ref or (g['lib'], g['split']) != (ref['lib'], ref['split']): BLOCK[w] = 'other library or split'; save('blocked.json', BLOCK); drop(k); return {'ok': False, 'why': BLOCK[w]}
    p = '%s/%s.%d.' % (RES, LAYER, i); cpu = float(d.get('cpu', 0)); wall = int(time.time() - j['t'])
    open(p + 'err', 'w').write(err); open(p + 'out', 'w').write(out); h = lambda s: hashlib.sha256(s.encode()).hexdigest()
    with open(p + 'rec.new', 'w') as o:
        o.write('layer=%s\npart=%d\nparts=%d\ncmd=%s\nrc=0\nstructures=%d\ncandidates=%d\nerr=%s\nout=%s\nsource=%s\nhost=%s\nwall=%d\ncpu=%dm%.3fs\nat=%s\nend=1\n' % (
            LAYER, i, PARTS, ' '.join(ARGS + ['-p', '%d/%d' % (i, PARTS)]), g['structures'], len(g['candidates']), h(err), h(out), re.sub(r'[^0-9a-f]', '', str(d.get('source', '')))[:64], w, wall, cpu // 60, cpu % 60, time.strftime('%FT%T%z')))
    os.replace(p + 'rec.new', p + 'rec'); jobs.pop(k); save('jobs.json', jobs)
    me['done'] += 1; me['structures'] += g['structures']; me['candidates'] += len(g['candidates']); return {'ok': True}
SPLIT = H + '/split'; SPOOL = SPLIT + '/spool'; CJ = load('cases.json', {})        # cases of parts that are taken apart: ../split/split.py offers them as files
def putback(k):
    j = CJ.pop(k); save('cases.json', CJ)
    if not j['check']:
        try: os.rename(SPOOL + '/' + j['case'] + '.out', SPOOL + '/' + j['case'] + '.job')
        except OSError: pass
def caseline(err, out, n):
    """(conflicts, candidates) of a finished case, or None"""
    w = re.search(r'^WORK conf=(\d+)', err, re.M); last = err.strip().split('\n')[-1]; C = [l for l in out.split('\n') if l]; lib = re.findall(r'^LIB (.*)$', err, re.M)
    if not w or len(lib) != 1 or not last.startswith('n=%s ' % conf['N']) or 'TERMINATED' in err or ' hard=0 ' not in last or ' structures=1 ' not in last or ' candidates=%d ' % len(C) not in last: return None
    if bool(n) != ('\nCUBE literals=%d' % n in '\n' + err) or any(not re.fullmatch(r'CAND [?-~]+', l) for l in C): return None
    ref = next(iter(glob.iglob('%s/res/%s.*.rec' % (RUN, LAYER))))[:-3]
    return (int(w[1]), len(C)) if lib[0] == re.search(r'^LIB (.*)$', open(ref + 'err').read(), re.M)[1] else None
def finishedcase():
    """a case that was decided here in 5 to 60 seconds: [name, cube, conflicts, candidates]"""
    away = {tuple(l.split()[:2]) for l in open(REM + '/cases.log')} if os.path.exists(REM + '/cases.log') else set(); L = []
    for f in glob.glob(SPLIT + '/*_*.log'):
        q = os.path.basename(f)[:-4]
        for x in map(str.split, open(f)):
            if len(x) == 6 and x[0] == 'DONE' and x[1] != '*' and x[5] == '.' and 5 < float(x[2]) < 60 and (q, x[1]) not in away: L.append([q, x[1], int(x[3]), int(x[4])])
    return random.choice(L) if L else None
def case(w, d):
    """a second client on a machine asks for a case; as long as the first one has more than two parts it gets only as many as there are cores to spare"""
    me = W.setdefault(w, {'checked': 0, 'done': 0, 'structures': 0, 'candidates': 0, 'first': time.time()}); me['seen'] = time.time()
    if not w.endswith('-cases'): return {'stop': 'wrong name'}
    if d.get('source') != open(REM + '/cube-source').read().strip(): return {'stop': 'solver from other sources than expected: git pull?'}
    if me.get('session') != d.get('session'):
        for k in [k for k, j in CJ.items() if j['w'] == w]: putback(k)
        me['session'] = str(d.get('session'))[:40]
    if w in BLOCK: return {'stop': 'blocked: ' + BLOCK[w]}
    now = time.time(); mine = [j for j in CJ.values() if j['w'] == w]; sp = d.get('spare')
    if sum(j['w'] == w[:-6] and now - j['beat'] < 300 for j in jobs.values()) > 2 and len(mine) >= (min(8, max(1, sp)) if isinstance(sp, int) else 2): return {'wait': 30}
    pend = sum(j['check'] for j in mine); chk = me['checked'] + pend < 4 or random.random() < 1 / EVERY
    if me['checked'] < 4 and me['checked'] + pend >= 4: return {'wait': 15}
    k = secrets.token_hex(8)
    if chk:
        c = finishedcase()
        if not c: return {'wait': 60}
        n = c[0]; st = open('%s/%s.st' % (SPLIT, n)).read(); opt = open(SPLIT + ('/opt' if int(st.split()[2]) <= 13 else '/opt14')).read().split(); j = {'cube': c[1], 'want': c[2:], 'case': n, 'limit': 3600}
    else:
        F = glob.glob(SPOOL + '/*.job'); random.shuffle(F)
        for f in F:
            try: os.rename(f, f[:-4] + '.out'); break        # whoever renames it has it
            except OSError: pass
        else: return {'wait': 15}
        os.utime(f[:-4] + '.out'); x = json.load(open(f[:-4] + '.out')); st, opt = x['st'], x['opt']; j = {'cube': x['cube'], 'case': os.path.basename(f)[:-4], 'limit': x['limit']}
    CJ[k] = dict(j, w=w, check=chk, t=now, beat=now); save('cases.json', CJ); opt = ['LIBRARY' if a == conf['LIB'] else a for a in opt]
    return {'id': k, 'case': j['case'].split('~')[0], 'args': opt + ['-f', 'STRUCTURE'], 'structure': ' '.join(st.split()), 'cube': j['cube'], 'limit': j['limit']}
def caseresult(w, d):
    k = d.get('id'); j = CJ.get(k); me = W.get(w)
    if not j or j['w'] != w: return {'ok': False, 'why': 'too late: this case was given to another'}
    me['seen'] = time.time(); err, out = str(d.get('err', '')), str(d.get('out', '')); late = d.get('timeout') is True; n = len(j['cube'].split(',')) if j['cube'] else 0
    r = None if late or d.get('rc') != 0 else caseline(err, out, n); secs = max(0., min(1e6, float(d.get('cpu', 0))))
    if not late and r is None or late and j['check']:
        putback(k); me['failed'] = me.get('failed', 0) + 1; open(REM + '/failed.log', 'a').write('%s %s case %s rc %s: %s\n' % (time.ctime(), w, j['case'], str(d.get('rc'))[:9], ascii(err[-200:])))
        if me['failed'] >= 5 and me['failed'] > me.get('cases', 0): BLOCK[w] = 'too many failures'; save('blocked.json', BLOCK)
        return {'ok': False, 'why': 'not a finished case'}
    if j['check']:
        putback(k)
        if list(r) != j['want']:
            BLOCK[w] = 'case of %s differs from the result here' % j['case']; save('blocked.json', BLOCK); open(REM + '/mismatch.%s.%s' % (w, k), 'w').write(json.dumps([j, r, err]))
            for q in [q for q, x in CJ.items() if x['w'] == w]: putback(q)
            return {'ok': False, 'why': BLOCK[w]}
        me['checked'] += 1; return {'ok': True, 'check': True}
    p = SPOOL + '/' + j['case']; CJ.pop(k); save('cases.json', CJ)
    try: os.rename(p + '.out', p + '.got')
    except OSError: return {'ok': False, 'why': 'too late: done elsewhere'}
    with open(p + '.res.new', 'w') as o: json.dump({'timeout': late, 'rc': d.get('rc') if not late else 124, 'out': out, 'err': err, 'secs': secs}, o)
    with open(REM + '/cases.log', 'a') as o: o.write('%s %s %s %s %s %.1f %s %s\n' % (j['case'].split('~')[0], j['cube'] or '*', 'STOPPED' if late else 'DONE', *(r or ('-', '-')), secs, w, d['source'] if re.fullmatch('[0-9a-f]{64}', str(d.get('source'))) else '?'))
    os.rename(p + '.res.new', p + '.res'); os.unlink(p + '.got'); me['cases'] = me.get('cases', 0) + 1; return {'ok': True}
def tidy():
    while True:
        time.sleep(TICK)
        with LOCK:
            for k in [k for k, j in jobs.items() if time.time() - j['beat'] > EXPIRE]: drop(k, True)
            for k in [k for k, j in CJ.items() if time.time() - j['beat'] > EXPIRE]: putback(k)
            for j in CJ.values():
                try: j['check'] or os.utime(SPOOL + '/' + j['case'] + '.out')
                except OSError: pass
        try: (time.time() - page[2] < 60 or time.time() - page[1] > 300) and status(True)                                        # also when nobody looks: the chart needs the numbers
        except Exception as e: print('status:', repr(e), flush=True)
        with LOCK:
            now = time.time()
            save('workers.json', {w: dict(v, busy=sorted(([j['part'], int(now - j['t']), j['check']] for j in jobs.values() if j['w'] == w), key=lambda x: -x[1]), incases=sorted(([j['case'].split('~')[0], int(now - j['t']), j['check']] for j in CJ.values() if j['w'] == w), key=lambda x: -x[1]), blocked=BLOCK.get(w, '')) for w, v in W.items()})
import importlib.util                                         # the numbers of ../status.py, which keeps what it has read
argv, sys.argv = sys.argv, ['status.py', RUN]; spec = importlib.util.spec_from_file_location('status', H + '/status.py'); ST = importlib.util.module_from_spec(spec); spec.loader.exec_module(ST); sys.argv = argv
TEST = load('tested.json', [])                               # [time, candidates ruled out], for the chart
page = [b'{}', 0, 0]; plock = threading.Lock(); HTML = open(os.path.dirname(os.path.abspath(__file__)) + '/status.html', 'rb').read()
def status(fresh=False):
    """visitors get the last version at once; tidy() makes a new one: every TICK seconds while somebody looks, else every 5 minutes"""
    if not fresh: page[2] = time.time()
    if page[1] and not fresh: return page[0]
    with plock:
        if time.time() - page[1] > 8:
            d = ST.data(); d['tested'] = TEST
            if not TEST or time.time() - TEST[-1][0] > 300 and d['cand'][1] != TEST[-1][1]: TEST.append([time.time(), d['cand'][1]]); save('tested.json', TEST)
            page[0] = json.dumps(d).encode(); page[1] = time.time()
        return page[0]
class S(BaseHTTPRequestHandler):
    server_version = 'ks'; sys_version = ''; timeout = 60
    def log_message(self, *a): pass
    def send(self, code, body, ctype='application/json'):
        self.send_response(code); self.send_header('Content-Type', ctype); self.send_header('Content-Length', str(len(body))); self.send_header('X-Content-Type-Options', 'nosniff'); self.end_headers(); self.wfile.write(body)
    def ok(self): return hmac.compare_digest(self.headers.get('X-Token', '').encode(), TOKEN.encode())
    def do_GET(self):
        if self.path == '/': return self.send(200, HTML, 'text/html; charset=utf-8')
        if self.path == '/order.json': return self.send(200, json.dumps(ST.order()).encode())
        if self.path == '/status.json': return self.send(200, status())
        n = self.path[7:] if self.path.startswith('/files/') else ''
        if not self.ok() or n not in os.listdir(FILES): return self.send(404, b'{}')
        self.send(200, open(FILES + '/' + n, 'rb').read(), 'application/octet-stream')
    def do_POST(self):
        try:
            if not self.ok(): return self.send(403, b'{"stop": "wrong token"}')
            n = int(self.headers.get('Content-Length', '0'))
            if not 0 < n <= MAXBODY: return self.send(413, b'{}')
            d = json.loads(self.rfile.read(n)); w = re.sub(r'[^A-Za-z0-9-]', '', str(d.get('name', '')))[:24]
            if not w: return self.send(400, b'{}')
            with LOCK:
                if self.path == '/job': r = newjob(w, d)
                elif self.path == '/result': r = result(w, d)
                elif self.path == '/case': r = case(w, d)
                elif self.path == '/caseresult': r = caseresult(w, d)
                elif self.path == '/beat':
                    for k in d.get('ids', []):
                        if k in CJ and CJ[k]['w'] == w: CJ[k]['beat'] = time.time()
                    mineids = [k for k in d.get('ids', []) if k in jobs and jobs[k]['w'] == w]
                    for k in mineids: jobs[k]['beat'] = time.time()
                    if w in W: W[w]['seen'] = time.time()
                    r = {'known': mineids}                       # a machine that is silent for EXPIRE seconds loses its parts
                elif self.path == '/giveup':
                    for k in d.get('ids', []):
                        if k in jobs and jobs[k]['w'] == w: drop(k)
                        if k in CJ and CJ[k]['w'] == w: putback(k)
                    r = {}
                else: return self.send(404, b'{}')
            self.send(200, json.dumps(r).encode())
        except (ValueError, KeyError, TypeError, AttributeError) as e: self.send(400, json.dumps({'error': type(e).__name__}).encode())
for j in CJ.values(): j['beat'] = time.time()                # given out before a restart
if __name__ == '__main__':
    threading.Thread(target=tidy, daemon=True).start(); ThreadingHTTPServer.daemon_threads = True
    print('http://%s:%d/  (token in %s/token)' % (ADDR, PORT, REM), flush=True); ThreadingHTTPServer((ADDR, PORT), S).serve_forever()
