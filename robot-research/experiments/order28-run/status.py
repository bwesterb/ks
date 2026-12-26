#!/usr/bin/env python3
"""status.py [-w] [RUNDIR] : progress of a run on one screen.  Only reads.
-w: refresh every 30 seconds until Ctrl-C.  Colours on a terminal, or with --color; NO_COLOR switches them off."""
import json, os, re, subprocess, sys, time
A = [a for a in sys.argv[1:] if not a.startswith('-')]
R = A[0] if A else os.path.expanduser('~/ks-results/order28/run')
COL = '--color' in sys.argv or (sys.stdout.isatty() and 'NO_COLOR' not in os.environ)
def c(code, s): return '\033[%sm%s\033[0m' % (code, s) if COL else s
GREEN, YELLOW, RED, CYAN, DIM, BOLD, MAG = '32', '33', '1;31', '36', '2', '1', '1;35'
def hms(s): s = int(s); return '%d:%02d:%02d' % (s // 3600, s // 60 % 60, s % 60)
def read(f):
    try: return open(R + '/' + f).read()
    except OSError: return ''
seen = {}                                                   # part -> (time, structures, candidates, cpu); records never change
base = {}                                                   # number of bases -> structures, seconds in the solver
KNOWN = {10: 3, 11: 46, 12: 1007, 13: 27473, 14: 644561}      # order 28, from separate lists
cand = {}                                                   # number of bases (triangles) -> candidates
def triangles(g):
    n = ord(g[0]) - 63; b = [(ord(x) - 63) >> k & 1 for x in g[1:] for k in range(5, -1, -1)]; A = [0] * n; i = 0
    for v in range(1, n):
        for u in range(v):
            if b[i]: A[u] |= 1 << v; A[v] |= 1 << u
            i += 1
    return sum(bin(A[u] & A[v]).count('1') for v in range(n) for u in range(v) if A[u] >> v & 1) // 3
def bar(d, n, w):
    k = w * d // n if n else 0
    return c(GREEN, '█' * k) + c(DIM, '░' * (w - k))
def show():
    L = [l.split()[:2] for l in read('layers.txt').splitlines() if l.strip()]; F = os.listdir(R + '/res'); now = time.time()
    E = R + '/../remote/res'; X = [f for f in (os.listdir(E) if os.path.isdir(E) else []) if f not in seen]      # done by other machines
    for f, d in [(f, 'res/') for f in F] + [(f, '../remote/res/') for f in X]:
        if not f.endswith('.rec') or f in seen: continue
        t = read(d + f); g = lambda k: int((re.search(r'^%s=(\d+)' % k, t, re.M) or [0, 0])[1])
        cpu = re.search(r'^cpu=(.*)$', t, re.M)
        for x in re.finditer(r'^T(\d+) n=(\d+) calls=\d+ time=([\d.]+)', read(d + f[:-4] + '.err'), re.M):
            q = base.setdefault(int(x[1]), [0, 0.]); q[0] += int(x[2]); q[1] += float(x[3])
        if g('candidates'):
            for x in read(d + f[:-4] + '.out').splitlines():
                if x.startswith('CAND '): k = triangles(x.split()[1]); cand[k] = cand.get(k, 0) + 1
        seen[f] = (os.path.getmtime(R + '/' + d + f), g('structures'), g('candidates'), sum(60 * int(x) + float(y) for x, y in re.findall(r'(\d+)m([\d.]+)s', cpu[1] if cpu else '')))
    N = sum(int(p) for _, p in L); D = len(seen); o = ['']
    pg = read('run.pgid').strip(); alive = bool(pg) and subprocess.run(['pgrep', '-g', pg], capture_output=True).returncode == 0
    o.append('  %s   %s' % (c(BOLD, 'Kochen-Specker search, order ' + (re.search(r'^N=(\d+)', read('conf.sh'), re.M) or ['', '?'])[1]), c('1;32', '● running') if alive else c(RED, '● not running') if D < N else c('1;32', '✔ all parts done')))
    o.append('\n  %s %s  %s of %s parts\n' % (bar(D, N, 60), c(BOLD, '%.1f%%' % (100 * D / N)), format(D, ','), format(N, ',')))
    for n, p in L:
        S = [v for f, v in seen.items() if f.rsplit('.', 2)[0] == n]; k = sum(v[2] for v in S)
        o.append('  bases %-4s %s %6d/%-6s %14s structures  %s  %7.1f CPU-h' % (n, bar(len(S), int(p), 20), len(S), p, format(sum(v[1] for v in S), ','), c(MAG if k else DIM, '%4d candidates' % k), sum(v[3] for v in S) / 3600))
    if base:
        o.append('\n  %s %s' % (c(BOLD, 'finished structures by number of bases'), c(DIM, '(share of the total where that is known; a 12+ part mixes them)')))
        a = sum(v[0] for v in base.values()); tt = sum(v[1] for v in base.values()) or 1; top = max(v[1] for v in base.values()) or 1; o28 = re.search(r'^N=28$', read('conf.sh'), re.M)
        for b in sorted(set(base) | set(cand)):
            n, t = base.get(b, (0, 0.)); k = KNOWN.get(b) if o28 else None
            o.append('    %2d bases %14s  %s   %s %4.1f%% of the time  %s' % (b, format(n, ','), c(CYAN, '%5.1f%%' % (100 * n / k)) if k else '      ', c(YELLOW, '█' * round(20 * t / top)) + ' ' * (20 - round(20 * t / top)), 100 * t / tt, c(MAG if cand.get(b) else DIM, '%6s candidates' % format(cand.get(b, 0), ','))))
    T = [l for f in F if f.endswith('.tries') for l in read('res/' + f).splitlines()]
    a, b = sum('result=timeout' in l for l in T), sum('result=fail' in l for l in T)
    o.append('\n  over the time limit: %s   failed: %s' % (c(YELLOW if a else GREEN, str(a)), c(RED if b else GREEN, str(b))))
    if D: o.append('  last part finished %s ago' % hms(now - max(v[0] for v in seen.values())))
    m = re.findall(r'^(\S+) start', read('run.log'), re.M)
    if alive and D and m:
        from datetime import datetime
        el = now - datetime.fromisoformat(m[-1]).timestamp(); h = min(1200, el); r = [v for v in seen.values() if v[0] > now - h]
        o.append('  speed, last %d minutes: %s and %s' % (h / 60, c(CYAN, format(round(len(r) * 3600 / h), ',') + ' parts/h'), c(CYAN, format(round(sum(v[1] for v in r) * 3600 / h), ',') + ' structures/h')))
        if len(r) > 50 and D < N: o.append('  at this pace %s to go %s' % (c(BOLD, 'about %.0f hours' % (h / len(r) * (N - D) / 3600)), c(DIM, '(rough: parts differ a lot, and slow ones come on top)')))
    W = []; sv = (re.search(r'^SOLVER=(.*)$', read('conf.sh'), re.M) or ['', ''])[1].strip('"'); P = {p: n for n, p in L}
    for l in subprocess.run(['ps', '-eo', 'etimes=,rss=,args='], capture_output=True, text=True).stdout.splitlines():
        x = l.split()
        if len(x) > 4 and x[2] == sv and '-p' in x:
            i, p = x[x.index('-p') + 1].split('/')
            if p in P: W.append((int(x[0]), P[p], i, int(x[1]) / 1024))
    if W:
        W.sort(reverse=True); o.append('\n  %s %s' % (c(BOLD, '%d workers on this machine' % len(W)), c(DIM, '(time on the present part; yellow from 10 minutes, red from 1 hour)')))
        q = ['bases %-4s part %6s %s %4.0f MB' % (n, i, c(RED if s >= 3600 else YELLOW if s >= 600 else GREEN, '%8s' % hms(s)), mb) for s, n, i, mb in W]; k = (len(q) + 1) // 2
        o += ['    ' + q[i] + ('     ' + q[i + k] if i + k < len(q) else '') for i in range(k)]
    if os.path.exists(R + '/../cand/verdicts.txt'):
        tot = sum(v[2] for k, v in seen.items() if isinstance(v, tuple) and len(v) > 2); out = len({l.split()[0] for l in read('../cand/verdicts.txt').splitlines() if ' OUT ' in l}); op = len(read('../cand/open.txt').splitlines()) if os.path.exists(R + '/../cand/open.txt') else 0
        o.append('\n  candidates: %s found, %s tested and ruled out, %s, %s' % (format(tot, ','), c(GREEN, format(out, ',')), c(RED, '%d OPEN' % op) if op else '0 open', c(YELLOW if tot > out + op else GREEN, '%s waiting for the test' % format(max(0, tot - out - op), ','))))
    try: M = json.loads(read('../remote/workers.json') or '{}')
    except ValueError: M = {}
    M = {w: v for w, v in M.items() if v['done'] or v['checked'] or v['busy'] or v['blocked']}
    if M:
        o.append('\n  %s' % c(BOLD, 'other machines'))
        for w, v in sorted(M.items()):
            ago = now - v['seen']; st = c(RED, 'blocked: ' + v['blocked']) if v['blocked'] else c(GREEN, '%d busy' % len(v['busy'])) if v['busy'] and ago < 180 else c(YELLOW, 'silent for ' + hms(ago)) if ago > 180 else c(YELLOW, 'waiting')
            sp = '   one worker %.2f times as fast as one here' % (v['here'] / v['cpu']) if v.get('cpu') else ''
            o.append('    %-20s %s   %d parts, %s structures, %d candidates%s' % (w, st, v['done'], format(v['structures'], ','), v['candidates'], sp))
            q = ['part %6s %s%s' % (i, c(RED if s >= 3600 else YELLOW if s >= 600 else GREEN, hms(s)), ' check' if k else '') for i, s, k in v['busy']]
            o += ['      ' + '    '.join(q[i:i + 4]) for i in range(0, len(q), 4)]
    return '\n'.join(o) + '\n'
def data():
    """the same as numbers, for the page of mac/server.py"""
    show(); now = time.time(); L = [l.split()[:2] for l in read('layers.txt').splitlines() if l.strip()]; N = sum(int(p) for _, p in L)
    m = re.findall(r'^(\S+) start', read('run.log'), re.M); from datetime import datetime
    t0 = datetime.fromisoformat(m[-1]).timestamp() if m else now; V = list(seen.values()); h = max(60, min(1200, now - t0)); r = [v for v in V if v[0] > now - h]
    away = set(f for f in (os.listdir(R + '/../remote/res') if os.path.isdir(R + '/../remote/res') else []) if f.endswith('.rec')); step = max(600, 600 * -(-(now - t0) // 36000)); H = {}
    for f, v in seen.items(): q = H.setdefault(int((v[0] - t0) // step), [0, 0]); q[f in away] += 1
    pg = read('run.pgid').strip(); T = [l for f in os.listdir(R + '/res') if f.endswith('.tries') for l in read('res/' + f).splitlines()]
    out = len({l.split()[0] for l in read('../cand/verdicts.txt').splitlines() if ' OUT ' in l}); op = len(read('../cand/open.txt').splitlines()); tot = sum(v[2] for v in V)
    sv = (re.search(r'^SOLVER=(.*)$', read('conf.sh'), re.M) or ['', ''])[1].strip('"'); P = {p: n for n, p in L}; W = []
    for l in subprocess.run(['ps', '-eo', 'etimes=,rss=,args='], capture_output=True, text=True).stdout.splitlines():
        x = l.split()
        if len(x) > 4 and x[2] == sv and '-p' in x:
            i, p = x[x.index('-p') + 1].split('/')
            if p in P: W.append([int(i), int(x[0]), False, P[p], round(int(x[1]) / 1024)])
    try: M = json.loads(read('../remote/workers.json') or '{}')
    except ValueError: M = {}
    tt = sum(v[1] for v in base.values()) or 1; o28 = re.search(r'^N=28$', read('conf.sh'), re.M)
    return {'order': int((re.search(r'^N=(\d+)', read('conf.sh'), re.M) or [0, 0])[1]), 'alive': bool(pg) and subprocess.run(['pgrep', '-g', pg], capture_output=True).returncode == 0,
        'done': len(V), 'parts': N, 'start': t0, 'now': now, 'last': max([v[0] for v in V], default=0), 'structures': sum(v[1] for v in V), 'cpu': sum(v[3] for v in V) / 3600,
        'layers': [[n, sum(f.rsplit('.', 2)[0] == n for f in seen), int(p)] for n, p in L], 'perhour': len(r) * 3600 / h, 'sperhour': sum(v[1] for v in r) * 3600 / h,
        'bases': [[b, base.get(b, (0, 0))[0], base.get(b, (0, 0.))[1] / tt, KNOWN.get(b) if o28 else None, cand.get(b, 0)] for b in sorted(set(base) | set(cand))],
        'history': {'step': step, 'bars': [H.get(k, [0, 0]) for k in range(max(H, default=-1) + 1)] if min(H, default=0) >= 0 else []},
        'timeouts': sum('result=timeout' in l for l in T), 'failed': sum('result=fail' in l for l in T), 'cand': [tot, out, op], 'here': sorted(W, key=lambda x: -x[1]),
        'macs': [dict(name=w, busy=v['busy'], blocked=v['blocked'], done=v['done'], checked=v['checked'], structures=v['structures'], candidates=v['candidates'], silent=now - v['seen'], speed=v['here'] / v['cpu'] if v.get('cpu') else None) for w, v in sorted(M.items()) if v['done'] or v['checked'] or v['busy'] or v['blocked']]}
try:
    while __name__ == '__main__':
        s = show()
        print(('\033[H\033[2J' if '-w' in sys.argv and sys.stdout.isatty() else '') + s, flush=True)
        if '-w' not in sys.argv: break
        time.sleep(30)
except KeyboardInterrupt: print()
