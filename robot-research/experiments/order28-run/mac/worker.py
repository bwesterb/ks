#!/usr/bin/env python3
"""worker.py URL TOKEN [options] : helps with the run of order 28.  For macOS (Apple silicon or Intel) and Linux; needs a C++ compiler, make and Python 3.9.
  --name NAME      name on the status page (default: the host name)
  --workers N      parts at the same time (default: the number of fast cores)
  --build          only build the solver, then stop
  --bench          redo parts that are finished on the main machine, compare results and CPU time, then stop; adds nothing to the run
  --bench-parts K  how many (default: as many as workers, at most 24)
  --cases          a second client next to the first: does cases of the parts that were too slow and are taken apart (../split).  While the first one is at
                   work it uses only the cores that has left free, later all fast ones.  Its solver is ../solver with ../split/cube.patch
  --battery        go on when a laptop runs on battery (default: pause until it is plugged in)
  --cxxflags F     other compiler flags than the default (for --build and --bench)
Stop with Ctrl-C: parts in progress are given back.  Sleep, a lost connection or a crash do no harm: the main machine takes back the parts of a
machine that is silent for 15 minutes, and still accepts a late result if nobody else has the part.  All files go to ~/.ks-worker.
The solver is ../solver, unchanged; nauty, CaDiCaL and the library come from the main machine and are checked against the hashes below."""
import argparse, hashlib, json, os, platform, re, shlex, signal, subprocess, sys, tarfile, threading, time, urllib.error, urllib.request, uuid
NEED = {'nauty_2.9.3.orig.tar.gz': '1e7f595d42411ae2b1423af31f78fea94d0932e5e1abed01eeba04d90505c824', 'cadical_2.1.3.orig.tar.gz': 'abfe890aa4ccda7b8449c7ad41acb113cfb8e7e8fbf5e49369075f9b00d70465', 'library.txt': '80a0e17a20a55557992b11432f988cdf16eeaffe699cf915c74f18cfe5fb7c73'}
HERE = os.path.dirname(os.path.abspath(__file__)); SRC = os.path.join(HERE, '..', 'solver'); W = os.path.expanduser('~/.ks-worker')
MAC = sys.platform == 'darwin'; ARM = platform.machine() in ('arm64', 'aarch64')
a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); a.add_argument('url'); a.add_argument('token'); a.add_argument('--name', default=platform.node().split('.')[0])
a.add_argument('--workers', type=int); a.add_argument('--build', action='store_true'); a.add_argument('--bench', action='store_true'); a.add_argument('--bench-parts', type=int); a.add_argument('--cxxflags'); a.add_argument('--battery', action='store_true'); a.add_argument('--cases', action='store_true'); a = a.parse_args(); URL = a.url.rstrip('/'); SESSION = uuid.uuid4().hex
if a.bench and a.cases: sys.exit('--bench or --cases, not both')
if a.bench: a.name += '-bench'
if a.cases: a.name = a.name[:18] + '-cases'                 # another name: the main machine takes the parts back when a client with the same name starts
def cores():
    if MAC:
        for k in ('hw.perflevel0.physicalcpu', 'hw.physicalcpu'):
            r = subprocess.run(['sysctl', '-n', k], capture_output=True, text=True)
            if r.returncode == 0: return int(r.stdout)
    return os.cpu_count() or 1
N = a.workers or cores(); SPARE = max(2, (os.cpu_count() or 1) - cores()) if MAC else 2
def call(path, d=None, tries=1):
    """POST d (or GET); None if the main machine cannot be reached"""
    for k in range(tries):
        try:
            q = urllib.request.Request(URL + path, data=None if d is None else json.dumps(dict(d, name=a.name, workers=N, session=SESSION)).encode(), headers={'X-Token': a.token, 'Content-Type': 'application/json'})
            with urllib.request.urlopen(q, timeout=60) as r: b = r.read()
            return b if d is None else json.loads(b)
        except urllib.error.HTTPError as e:
            if e.code == 403: sys.exit('the main machine refuses the token')
            err = e
        except OSError as e: err = e
        if k + 1 < tries: time.sleep(min(60, 5 * (k + 1)))
    print('no answer from %s: %s' % (URL, err), flush=True); return None
sha = lambda b: hashlib.sha256(b).hexdigest()
def run(cmd, cwd, log):
    with open(os.path.join(W, log), 'a') as o:
        if subprocess.run(cmd, cwd=cwd, stdout=o, stderr=subprocess.STDOUT).returncode: sys.exit('failed: %s\nsee %s' % (' '.join(cmd), os.path.join(W, log)))
def patched():
    """a copy of the solver with the patch that lets it start from given pairs"""
    p = os.path.join(HERE, '..', 'split', 'cube.patch'); F = sorted(f for f in os.listdir(SRC) if f.endswith(('.h', '.cpp')))
    d = os.path.join(W, 'cube-src.' + sha(b''.join(open(x, 'rb').read() for x in [p] + [os.path.join(SRC, f) for f in F]))[:16])
    if not os.path.isdir(d):
        t = '%s.%d' % (d, os.getpid()); os.makedirs(t)
        for f in F: open(os.path.join(t, f), 'wb').write(open(os.path.join(SRC, f), 'rb').read())
        run(['patch', '-s', '-p1', '-i', os.path.abspath(p)], t, 'build.log'); os.rename(t, d)
    return d
def build():
    global SRC
    os.makedirs(W, exist_ok=True)
    if a.cases: SRC = patched()
    for f, h in NEED.items():
        p = os.path.join(W, f)
        if os.path.exists(p) and sha(open(p, 'rb').read()) == h: continue
        b = call('/files/' + f, tries=3)
        if b is None or sha(b) != h: sys.exit('%s: missing or not the expected file' % f)
        open(p, 'wb').write(b)
    nd, cd = os.path.join(W, 'nauty2_9_3'), os.path.join(W, 'cadical-rel-2.1.3'); cxx = os.environ.get('CXX', 'c++')
    for t, d in (('nauty_2.9.3.orig.tar.gz', nd), ('cadical_2.1.3.orig.tar.gz', cd)):
        if not os.path.isdir(d):
            with tarfile.open(os.path.join(W, t)) as f: f.extractall(W, **({'filter': 'data'} if hasattr(tarfile, 'data_filter') else {}))
    if not os.path.exists(nd + '/nautyL1.a'): print('building nauty', flush=True); run(['./configure'], nd, 'build.log'); run(['make', 'nautyL1.a'], nd, 'build.log')
    if not os.path.exists(cd + '/build/libcadical.a'): print('building CaDiCaL', flush=True); run(['./configure'], cd, 'build.log'); run(['make', '-C', 'build', '-j%d' % N, 'libcadical.a'], cd, 'build.log')
    os.makedirs(W + '/include', exist_ok=True)
    if not os.path.lexists(W + '/include/nauty'): os.symlink(nd, W + '/include/nauty')
    flags = shlex.split(a.cxxflags) if a.cxxflags else ['-O3', '-mcpu=native' if ARM else '-march=native']
    src = b''.join(open(os.path.join(d, f), 'rb').read() for d in (SRC, HERE + '/compat') for f in sorted(os.listdir(d)) if f.endswith(('.h', '.cpp')))
    ver = subprocess.run([cxx, '--version'], capture_output=True).stdout; tag = sha(src + repr((flags, cxx)).encode() + ver)[:16]; b = os.path.join(W, 'solver.' + tag)
    if not os.path.exists(b):
        print('building the solver:', cxx, *flags, flush=True)
        run([cxx, *flags, '-std=c++17'] + (['-I' + HERE + '/compat'] if ARM else []) + ['-I' + W + '/include', '-I' + cd + '/src', '-o', b + '.new', SRC + '/kbH.cpp', nd + '/nautyL1.a', cd + '/build/libcadical.a'], W, 'build.log'); os.replace(b + '.new', b)
    return b, sha(src)
BIN, SOURCE = build(); print('solver:', BIN, flush=True)
if a.build: sys.exit()
if MAC: subprocess.Popen(['caffeinate', '-s', '-w', str(os.getpid())])                # on mains power: no sleep while this runs (closing the lid still does it)
stop = threading.Event(); paused = threading.Event(); active = {}; procs = set(); L = threading.Lock(); tot = [0., 0.]
signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(KeyboardInterrupt()))
def one(j):
    """runs a part; returns the answer of the main machine"""
    d = os.path.join(W, 'tmp.%d.%s' % (os.getpid(), re.sub(r'\W', '', j['id']))); args = [str(x) for x in j['args']]
    if not re.fullmatch(r'\d+', args[0]) or any(not re.fullmatch(r'-?[\w,./+-]+', x) for x in args): sys.exit('strange arguments from the main machine')
    args = [os.path.join(W, 'library.txt') if x == 'LIBRARY' else x for x in args]
    with open(d + '.out', 'w+') as o, open(d + '.err', 'w+') as e:
        t = time.monotonic(); p = subprocess.Popen(['nice', '-n', '10', BIN] + args, stdout=o, stderr=e, stdin=subprocess.DEVNULL, env={'LC_ALL': 'C', 'PATH': os.environ['PATH']}, start_new_session=True)
        with L:
            active[j['id']] = p; procs.add(p)
            if paused.is_set(): p.send_signal(signal.SIGSTOP)
        cpu = 0.; late = False
        while True:
            pid, st, ru = os.wait4(p.pid, os.WNOHANG)
            if pid: cpu = ru.ru_utime + ru.ru_stime; p.returncode = os.waitstatus_to_exitcode(st); break
            if stop.is_set() or time.monotonic() - t > j['limit'] and not late: late = True; p.kill()
            time.sleep(0.2)
        with L: active.pop(j['id'], None); procs.discard(p)
        o.seek(0); e.seek(0); out, err = o.read(), e.read()
    os.unlink(d + '.out'); os.unlink(d + '.err')
    if stop.is_set(): return None
    r = call('/result', {'id': j['id'], 'rc': p.returncode, 'out': out, 'err': err, 'cpu': cpu, 'source': SOURCE}, tries=1000)
    s = re.search(r' structures=(\d+)', err.splitlines()[-1]) if err else None
    x = 'part %5d  %8s structures  %4d candidates  %7.1f s CPU' % (j['part'], s[1] if s else '?', out.count('CAND '), cpu)
    if r and r.get('here'):
        with L: tot[0] += cpu; tot[1] += r['here']
        x += '  (main machine: %.1f s, this one is %.2f times as fast)' % (r['here'], r['here'] / max(cpu, .01))
    print(time.strftime('%H:%M:%S'), x, 'ok' if r and r['ok'] else 'NOT ACCEPTED: %s' % (r or {}).get('why', 'no answer'), flush=True); return r
def onecase(j):
    """runs a case; the time limit counts only while the solver runs, not when the Mac sleeps or pauses"""
    d = os.path.join(W, 'tmp.%d.%s' % (os.getpid(), re.sub(r'\W', '', j['id']))); args = [str(x) for x in j['args']]
    if not re.fullmatch(r'\d+', args[0]) or any(not re.fullmatch(r'-?[\w,./+-]+', x) for x in args) or not re.fullmatch(r'S [\d, ]+', j['structure']) or not re.fullmatch(r'[\d,+-]*', j['cube']): sys.exit('strange arguments from the main machine')
    open(d + '.st', 'w').write(j['structure'] + '\n'); args = [{'LIBRARY': os.path.join(W, 'library.txt'), 'STRUCTURE': d + '.st'}.get(x, x) for x in args]
    with open(d + '.out', 'w+') as o, open(d + '.err', 'w+') as e:
        p = subprocess.Popen(['nice', '-n', '10', BIN] + args, stdout=o, stderr=e, stdin=subprocess.DEVNULL, env={'LC_ALL': 'C', 'PATH': os.environ['PATH'], **({'CUBE': j['cube']} if j['cube'] else {})}, start_new_session=True)
        with L:
            active[j['id']] = p; procs.add(p)
            if paused.is_set(): p.send_signal(signal.SIGSTOP)
        used = 0.; late = False; t = time.monotonic()
        while True:
            pid, st, ru = os.wait4(p.pid, os.WNOHANG)
            if pid: cpu = ru.ru_utime + ru.ru_stime; p.returncode = os.waitstatus_to_exitcode(st); break
            u = time.monotonic(); used += 0 if paused.is_set() else min(2, u - t); t = u
            if stop.is_set(): p.kill()
            elif used > j['limit'] and not late: late = True; p.kill()
            time.sleep(0.2)
        with L: active.pop(j['id'], None); procs.discard(p)
        o.seek(0); e.seek(0); out, err = o.read(), e.read()
    for x in ('.st', '.out', '.err'): os.unlink(d + x)
    if stop.is_set(): return
    late = late and p.returncode != 0
    r = call('/caseresult', {'id': j['id'], 'rc': p.returncode, 'timeout': late, 'out': '' if late else out, 'err': '' if late else err, 'cpu': cpu, 'source': SOURCE}, tries=1000)
    print(time.strftime('%H:%M:%S'), 'case of %-16s %7.1f s CPU  %s' % (j['case'], cpu, 'stopped at the limit, will be split further' if late else '%d candidates' % out.count('CAND ')), ('ok, same as on the main machine' if r.get('check') else 'ok') if r and r.get('ok') else 'NOT ACCEPTED: %s' % (r or {}).get('why', 'no answer'), flush=True)
def caseloop(k):
    while not stop.is_set():
        if paused.is_set(): stop.wait(5); continue
        j = call('/case', {'spare': SPARE, 'source': SOURCE})
        if not j: stop.wait(60); continue
        if 'wait' in j: stop.wait(j['wait']); continue
        if 'id' not in j: print('stopping:', j.get('stop', j.get('error')), flush=True); return
        onecase(j)
def loop(k):
    while not stop.is_set():
        if paused.is_set(): stop.wait(5); continue
        j = call('/job', {})
        if not j: stop.wait(60); continue                    # not at home, or the main machine is down: keep trying
        if 'wait' in j: stop.wait(j['wait']); continue
        if 'id' not in j: print('stopping:', j.get('stop', j.get('error')), flush=True); return
        one(j)
def beat():
    """tells the main machine every minute that this one is still at work; a paused machine is silent on purpose"""
    while not stop.wait(60):
        with L: ids = list(active)
        if ids and not paused.is_set(): call('/beat', {'ids': ids})
def battery():
    while not stop.is_set():
        b = "'Battery Power'" in subprocess.run(['pmset', '-g', 'batt'], capture_output=True, text=True).stdout
        if b != paused.is_set():
            print(time.strftime('%H:%M:%S'), 'on battery: paused' if b else 'plugged in: going on', flush=True)
            with L:
                (paused.set if b else paused.clear)()
                for p in procs: p.send_signal(signal.SIGSTOP if b else signal.SIGCONT)
        stop.wait(10)
todo = list(range(min(24, a.bench_parts or N))); bad = []
def bench():
    while not stop.is_set():
        with L:
            if not todo: return
            k = todo.pop(0)
        j = call('/job', {'bench': k}, tries=3)
        if not j or 'id' not in j: print('no part:', j); bad.append(k); return
        r = one(j)
        if not r or not r['ok']: bad.append(k)
threading.Thread(target=beat, daemon=True).start()
if MAC and not a.battery: threading.Thread(target=battery, daemon=True).start()
t0 = time.time()
T = [threading.Thread(target=bench if a.bench else caseloop if a.cases else loop, args=() if a.bench else (k,), daemon=True) for k in range(N)]
print('%d workers, name %s; Ctrl-C stops' % (N, a.name), flush=True)
try:
    for t in T: t.start()
    while any(t.is_alive() for t in T): time.sleep(0.5)
except KeyboardInterrupt:
    print('\nstopping, giving parts back', flush=True)
    with L: ids = list(active)
    stop.set(); call('/giveup', {'ids': ids})
    for t in T: t.join(5)
if a.bench and not stop.is_set():
    print('RESULTS %s' % ('ALL THE SAME as on the main machine' if not bad else 'DIFFER OR MISSING: %s' % bad))
    if tot[0]: print('CPU here %.1f s, main machine %.1f s: one worker here is %.2f times as fast as one there (which has 21 running); wall time %.0f s with %d workers' % (tot[0], tot[1], tot[1] / tot[0], time.time() - t0, N))
