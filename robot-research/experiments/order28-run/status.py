#!/usr/bin/env python3
"""status.py [-w] [RUNDIR] : progress of a run on one screen.  Only reads.
-w: refresh every 30 seconds until Ctrl-C.  Colours on a terminal, or with --color; NO_COLOR switches them off."""
import os, re, subprocess, sys, time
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
def bar(d, n, w):
    k = w * d // n if n else 0
    return c(GREEN, '█' * k) + c(DIM, '░' * (w - k))
def show():
    L = [l.split()[:2] for l in read('layers.txt').splitlines() if l.strip()]; F = os.listdir(R + '/res'); now = time.time()
    for f in F:
        if not f.endswith('.rec') or f in seen: continue
        t = read('res/' + f); g = lambda k: int((re.search(r'^%s=(\d+)' % k, t, re.M) or [0, 0])[1])
        cpu = re.search(r'^cpu=(.*)$', t, re.M)
        seen[f] = (os.path.getmtime(R + '/res/' + f), g('structures'), g('candidates'), sum(60 * int(x) + float(y) for x, y in re.findall(r'(\d+)m([\d.]+)s', cpu[1] if cpu else '')))
    N = sum(int(p) for _, p in L); D = len(seen); o = ['']
    pg = read('run.pgid').strip(); alive = bool(pg) and subprocess.run(['pgrep', '-g', pg], capture_output=True).returncode == 0
    o.append('  %s   %s' % (c(BOLD, 'Kochen-Specker search, order ' + (re.search(r'^N=(\d+)', read('conf.sh'), re.M) or ['', '?'])[1]), c('1;32', '● running') if alive else c(RED, '● not running') if D < N else c('1;32', '✔ all parts done')))
    o.append('\n  %s %s  %s of %s parts\n' % (bar(D, N, 60), c(BOLD, '%.1f%%' % (100 * D / N)), format(D, ','), format(N, ',')))
    for n, p in L:
        S = [v for f, v in seen.items() if f.rsplit('.', 2)[0] == n]; k = sum(v[2] for v in S)
        o.append('  bases %-4s %s %6d/%-6s %14s structures  %s  %7.1f CPU-h' % (n, bar(len(S), int(p), 20), len(S), p, format(sum(v[1] for v in S), ','), c(MAG if k else DIM, '%4d candidates' % k), sum(v[3] for v in S) / 3600))
    T = [l for f in F if f.endswith('.tries') for l in read('res/' + f).splitlines()]
    a, b = sum('result=timeout' in l for l in T), sum('result=fail' in l for l in T)
    o.append('\n  over the time limit: %s   failed: %s' % (c(YELLOW if a else GREEN, str(a)), c(RED if b else GREEN, str(b))))
    if D: o.append('  last part finished %s ago' % hms(now - max(v[0] for v in seen.values())))
    m = re.findall(r'^(\S+) start', read('run.log'), re.M)
    if alive and D and m:
        from datetime import datetime
        el = now - datetime.fromisoformat(m[-1]).timestamp(); h = min(3600, el); r = [v for v in seen.values() if v[0] > now - h]
        o.append('  speed, last %d minutes: %s and %s' % (h / 60, c(CYAN, format(round(len(r) * 3600 / h), ',') + ' parts/h'), c(CYAN, format(round(sum(v[1] for v in r) * 3600 / h), ',') + ' structures/h')))
        if len(r) > 50 and D < N: o.append('  at this pace %s to go %s' % (c(BOLD, 'about %.0f hours' % (h / len(r) * (N - D) / 3600)), c(DIM, '(rough: parts differ a lot, and slow ones come on top)')))
    W = []; sv = (re.search(r'^SOLVER=(.*)$', read('conf.sh'), re.M) or ['', ''])[1].strip('"'); P = {p: n for n, p in L}
    for l in subprocess.run(['ps', '-eo', 'etimes=,rss=,args='], capture_output=True, text=True).stdout.splitlines():
        x = l.split()
        if len(x) > 4 and x[2] == sv and '-p' in x:
            i, p = x[x.index('-p') + 1].split('/')
            if p in P: W.append((int(x[0]), P[p], i, int(x[1]) / 1024))
    if W:
        W.sort(reverse=True); o.append('\n  %s %s' % (c(BOLD, '%d workers' % len(W)), c(DIM, '(time on the present part; yellow from 10 minutes, red from 1 hour)')))
        q = ['bases %-4s part %6s %s %4.0f MB' % (n, i, c(RED if s >= 3600 else YELLOW if s >= 600 else GREEN, '%8s' % hms(s)), mb) for s, n, i, mb in W]; k = (len(q) + 1) // 2
        o += ['    ' + q[i] + ('     ' + q[i + k] if i + k < len(q) else '') for i in range(k)]
    return '\n'.join(o) + '\n'
try:
    while True:
        s = show()
        print(('\033[H\033[2J' if '-w' in sys.argv and sys.stdout.isatty() else '') + s, flush=True)
        if '-w' not in sys.argv: break
        time.sleep(30)
except KeyboardInterrupt: print()
