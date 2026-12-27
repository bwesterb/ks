#!/usr/bin/env python3
"""split.py NAME PROCS SECONDS : decides the one structure in NAME.st with kb.cube, in pieces.
A case that takes longer than SECONDS (doubling per level) is split on a ray v with one base: its possible partners w1..wk give the cases
+w1 | -w1+w2 | -w1-w2+w3 | ... | none of them.  These cover everything whatever the list is, so nothing rests on it being right.
NAME.log holds one line per case (DONE cube cpu conflicts candidates, or SPLIT cube v w1,..,wk); a restart goes on from there.  check() walks the tree again."""
import glob, json, os, random, re, resource, secrets, subprocess, sys, threading, time
name, P, SEC = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])      # the file threads, if there is one, replaces PROCS: cases on offer at the same time
H = os.path.dirname(os.path.abspath(__file__)); os.chdir(H)
if os.path.exists('threads'): P = int(open('threads').read())
line = open(name + '.st').read().split(); N, m = int(line[1]), int(line[2]); B = [tuple(map(int, b.split(','))) for b in line[3:]]; assert len(B) == m
A = [set() for _ in range(N)]; deg = [0] * N
for b in B:
    for x in b: A[x] |= set(b) - {x}; deg[x] += 1
def ok(u, v): return u != v and v not in A[u] and not A[u] & A[v] and not any(A[x] & A[v] for x in A[u])
OPT = open('opt' if m <= 13 else 'opt14').read().split(); LOG = name + '.log'; FORCE = int(os.environ.get('FORCE', 0)); L = threading.Lock(); done = {}; split = {}
def kids(cube, v, W): return [cube + tuple('-%d-%d' % (v, x) for x in W[:i]) + (('+%d-%d' % (v, W[i]),) if i < len(W) else ()) for i in range(len(W) + 1)]
def choose(cube):
    no = {frozenset(map(int, c[1:].split('-'))) for c in cube if c[0] == '-'}; yes = [frozenset(map(int, c[1:].split('-'))) for c in cube if c[0] == '+']; G = [set(a) for a in A]
    for e in yes: u, v = e; G[u].add(v); G[v].add(u)
    def free(u, v): return ok(u, v) and v not in G[u] and frozenset((u, v)) not in no and not G[u] & G[v] and not any(G[x] & G[v] for x in G[u])
    c = [(len(W), -sum(len(G[x]) for x in A[v]), v, W) for v in range(N) if len(G[v]) == 2 for W in [[w for w in range(N) if free(v, w)]] if W]      # without a possible partner the only child would be the case itself, for ever
    if c: _, _, v, W = min(c); return v, W
    v = min(range(N), key=lambda v: (-sum(free(v, w) for w in range(N)), v)); W = [w for w in range(N) if free(v, w)]; return (v, W[:6]) if W else None         # None: nothing left to split on
for l in open(LOG) if os.path.exists(LOG) else []:
    x = l.split()
    if x[-1] != '.': continue
    c = tuple(x[1].split(',')) if x[1] != '*' else ()
    if x[0] == 'DONE': done[c] = (float(x[2]), int(x[3]), int(x[4]))
    else: split[c] = (int(x[2]), [int(w) for w in x[3].split(',')])
todo = []; run = 0
def walk(c, f):
    if c in split: [walk(k, f) for k in kids(c, *split[c])]
    else: f(c)
walk((), lambda c: c in done or todo.append(c)); log = open(LOG, 'a')
def take(name='slot', most=None):    # one of the slots shared by everything the splitter runs; their number is in the file slots.  First a short wait, so that others get a turn
    import fcntl, random
    time.sleep(0 if most else random.random() * 2)
    while True:
        try: n = int(open('slots').read())
        except (OSError, ValueError): n = 4
        for i in random.sample(range(most or n), most or n):
            f = open('%s.%d' % (name, i), 'w')
            try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); return f
            except OSError: f.close()
        time.sleep(0.5)
def one(c):
    """a case is put on offer in spool/ID.job.  Whoever renames that file has it: a slot here (.mine) or ../mac/server.py for another machine (.out, answer in .res)"""
    last_one = not choose(c)
    if not last_one and sum(x[0] == '+' for x in c) < FORCE and len(done) + len(split) < 4000 and not (c and all(x[0] == '-' for x in c)):      # for tests
        v, W = choose(c)
        with L: split[c] = (v, W); todo.extend(kids(c, v, W)); log.write('SPLIT %s %d %s .\n' % (','.join(c) or '*', v, ','.join(map(str, W)))); log.flush()
        return
    lim = SEC * 2 ** min(4, sum(x[0] == '+' for x in c)) if c else SEC; lim = 7 * 86400 if last_one else lim; s = ','.join(c); r0 = time.time()
    k = 'spool/%s~%s' % (name, secrets.token_hex(6)); r = None
    with open(k + '.new', 'w') as o: json.dump({'name': name, 'cube': s, 'limit': lim, 'opt': OPT, 'st': ' '.join(line)}, o)
    os.rename(k + '.new', k + '.job')
    while r is None:
        time.sleep(0.5 + random.random())
        if os.path.exists(k + '.res'):
            d = json.load(open(k + '.res')); os.unlink(k + '.res'); r = subprocess.CompletedProcess([], 124 if d['timeout'] else d['rc'], d['out'], d['err']); r0 = time.time() - d['secs']; break
        for x, age in (('.out', 1800), ('.got', 300)):       # the server keeps .out fresh as long as the other machine is at work
            try:
                if time.time() - os.path.getmtime(k + x) > age: os.rename(k + x, k + '.job')
            except OSError: pass
        slot = tryslot() if os.path.exists(k + '.job') else None
        if not slot: continue
        try: os.rename(k + '.job', k + '.mine')
        except OSError: slot.close(); continue
        r0 = time.time()
        try: r = subprocess.run(['timeout', str(lim), 'nice', '-n', '6', './kb.cube'] + OPT + ['-f', name + '.st'], env={'LC_ALL': 'C', 'PATH': os.environ['PATH'], **({'CUBE': s} if s else {})}, capture_output=True, text=True)
        except Exception as e: print('ERROR', e, flush=True); os._exit(2)
        slot.close(); os.unlink(k + '.mine')
    e = r.stderr; w = re.search(r'^WORK conf=(\d+)', e, re.M); last = e.strip().split('\n')[-1]; C = [l for l in r.stdout.split('\n') if l]
    if r.returncode == 124:
        v, W = choose(c)
        with L: split[c] = (v, W); todo.extend(k for k in kids(c, v, W)); log.write('SPLIT %s %d %s .\n' % (s or '*', v, ','.join(map(str, W)))); log.flush()
        return
    if r.returncode or not w or not last.startswith('n=%d ' % N) or ' hard=0 ' not in last or ' structures=1 ' not in last or bool(s) != ('\nCUBE literals=%d' % len(c) in '\n' + e) or any(not l.startswith('CAND ') for l in C) or ' candidates=%d ' % len(C) not in last: print('BAD', s, r.returncode, e[-300:], flush=True); os._exit(2)
    with L:
        if C: open(name + '.cand', 'a').write('\n'.join(C) + '\n')
        done[c] = (time.time() - r0, int(w[1]), len(C)); log.write('DONE %s %.1f %d %d .\n' % (s or '*', *done[c])); log.flush()
def tryslot():
    import fcntl
    try: n = int(open('slots').read())
    except (OSError, ValueError): n = 4
    for i in random.sample(range(n), n):
        f = open('slot.%d' % i, 'w')
        try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); return f
        except OSError: f.close()
def loop():
    global run
    while True:
        with L:
            c = todo.pop() if todo else None
            if c is not None: run += 1
            elif not run: return
        if c is None: time.sleep(0.2); continue
        one(c)
        with L: run -= 1
os.makedirs('spool', exist_ok=True)
for f in glob.glob('spool/%s~*' % glob.escape(name)): os.unlink(f)       # of a run of this program that was stopped
t0 = time.time(); T = [threading.Thread(target=loop) for _ in range(P)]; [t.start() for t in T]; [t.join() for t in T]
miss = []; walk((), lambda c: c in done or miss.append(c)); c = resource.getrusage(resource.RUSAGE_CHILDREN)
print('%s %s: %d cases, %d splits, slowest %.0f s, %d conflicts, %d candidates; wall %.0f s, CPU %.0f s (with the cases that were stopped)' % (name, 'COMPLETE' if not miss else 'INCOMPLETE', len(done), len(split), max(x[0] for x in done.values()), sum(x[1] for x in done.values()), sum(x[2] for x in done.values()), time.time() - t0, c.ru_utime + c.ru_stime))
