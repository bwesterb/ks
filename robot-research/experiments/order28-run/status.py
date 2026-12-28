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
seen = {}                                                   # part -> (time, structures, candidates, cpu, machine ('' = this one), wall time); records never change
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
    k = int(w * d // n) if n else 0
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
        seen[f] = (os.path.getmtime(R + '/' + d + f), g('structures'), g('candidates'), sum(60 * int(x) + float(y) for x, y in re.findall(r'(\d+)m([\d.]+)s', cpu[1] if cpu else '')), (re.search(r'^host=(.*)$', t, re.M) or ['', ''])[1] if d != 'res/' else '', g('wall'))
    N = sum(int(p) for _, p in L); D = len(seen); o = ['']
    pg = read('run.pgid').strip(); alive = bool(pg) and subprocess.run(['pgrep', '-g', pg], capture_output=True).returncode == 0
    o.append('  %s   %s' % (c(BOLD, 'Kochen-Specker search, order ' + (re.search(r'^N=(\d+)', read('conf.sh'), re.M) or ['', '?'])[1]), c('1;32', '● running') if alive else c('1;32', '● only slow parts left, being solved') if subprocess.run(['pgrep', '-f', '^python3 hard2.py'], capture_output=True).returncode == 0 else c(RED, '● not running') if D < N else c('1;32', '✔ all parts done')))
    sp = splits(); fin = sum(x[6] for x in sp); o.append('\n  %s %s  %s of %s parts' % (bar(D + fin, N, 60), c(BOLD, '%.1f%%' % (100 * (D + fin) / N)), format(D + fin, ','), format(N, ',')))
    if sp:
        w = slowwork(sp); a, b = (w['done'], w['done'] + w['left']) if w else (sum(1 if x[6] else x[5] or 0 for x in sp), len(sp))
        o.append('  %s %s  slow parts: %d of %d finished%s' % (bar(a, b, 60), c(BOLD, '%4.0f%%' % (100 * a / b)), fin, len(sp), '; %.0f CPU-hours done, roughly %.0f left' % (w['done'], w['left']) if w else ''))
        if w and w['eta']: o.append('  everything ready in roughly %.0f to %.0f hours' % (w['eta'][0] / 3600, w['eta'][1] / 3600))
    o.append('')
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
    if sp:
        Q = [x[0] for x in sp if not x[1] and not x[6]]; F = [x[0] for x in sp if x[6]]; o.append('\n  %s' % c(BOLD, 'slow parts, taken apart'))
        for x in sp:
            if x[1] and not x[6]: g = round(20 * (x[5] or 0)); o.append('    part %-7s %s %4s  %4d hard structure%s left, %4d cases solved, %5.1f CPU-h' % (x[0], c(CYAN, '█' * g) + c(DIM, '░' * (20 - g)), '%.0f%%' % (100 * x[5]) if x[5] is not None else '-', x[1] - x[2], ' ' if x[1] - x[2] == 1 else 's', x[3], x[4] / 3600))
        for t, l in (('waiting', Q), ('finished', F)):
            for i in range(0, len(l), 14): o.append('    %-9s %s' % ('%s %d:' % (t, len(l)) if not i else '', ' '.join(l[i:i + 14])))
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
        W.sort(reverse=True); o.append('\n  %s %s' % (c(BOLD, '%d workers on this machine: %d on ordinary parts, %d on slow ones' % (len(W) + len(herecases()), len(W), len(herecases()))), c(DIM, '(time on the present part; yellow from 10 minutes, red from 1 hour)')))
        q = ['bases %-4s part %6s %s %4.0f MB' % (n, i, c(RED if s >= 3600 else YELLOW if s >= 600 else GREEN, '%8s' % hms(s)), mb) for s, n, i, mb in W]; k = (len(q) + 1) // 2
        o += ['    ' + q[i] + ('     ' + q[i + k] if i + k < len(q) else '') for i in range(k)]
    if os.path.exists(R + '/../cand/verdicts.txt'):
        tot = sum(v[2] for k, v in seen.items() if isinstance(v, tuple) and len(v) > 2); out = len({l.split()[0] for l in read('../cand/verdicts.txt').splitlines() if ' OUT ' in l}); op = len(read('../cand/open.txt').splitlines()) if os.path.exists(R + '/../cand/open.txt') else 0
        o.append('\n  candidates: %s found, %s tested and ruled out, %s, %s' % (format(tot, ','), c(GREEN, format(out, ',')), c(RED, '%d OPEN' % op) if op else '0 open', c(YELLOW if tot > out + op else GREEN, '%s waiting for the test' % format(max(0, tot - out - op), ','))))
    try: M = json.loads(read('../remote/workers.json') or '{}')
    except ValueError: M = {}
    M = {w: v for w, v in M.items() if v['done'] or v['checked'] or v['busy'] or v['blocked'] or v.get('incases')}
    if M:
        o.append('\n  %s' % c(BOLD, 'other machines'))
        for w, v in sorted(M.items(), key=lambda x: (x[0].endswith('-cases'), x[0])):
            ago = now - v['seen']; st = c(RED, 'blocked: ' + v['blocked']) if v['blocked'] else c(GREEN, '%d busy' % len(v['busy'] + v.get('incases', []))) if (v['busy'] or v.get('incases')) and ago < 180 else c(YELLOW, 'silent for ' + hms(ago)) if ago > 180 else c(YELLOW, 'waiting')
            sp = '   one worker %.2f times as fast as one here' % (v['here'] / v['cpu']) if v.get('cpu') else ''
            o.append('    %-20s %s   %d parts, %s structures, %d candidates%s' % (w, st, v['done'], format(v['structures'], ','), v['candidates'], sp))
            if w.endswith('-cases'): o[-1] = '    %-20s %s   %d cases of slow parts, %d checks matched' % (w, st, v.get('cases', 0), v['checked'])
            q = ['part %6s %s%s' % (i, c(RED if s >= 3600 else YELLOW if s >= 600 else GREEN, hms(s)), ' check' if k else '') for i, s, k in v['busy']] + ['case of %-10s %s%s' % (i.replace('12+.', ''), hms(s), ' check' if k else '') for i, s, k in v.get('incases', [])]
            o += ['      ' + '    '.join(q[i:i + 4]) for i in range(0, len(q), 4)]
    return '\n'.join(o) + '\n'
ORDER = []
def order():
    """run.sh's order of the parts; it starts at the front, the other machines at the back"""
    if not ORDER:
        a = ''.join('%s %d\n' % (n, i) for n, p in (l.split()[:2] for l in read('layers.txt').splitlines() if l.strip()) for i in range(int(p)))
        ORDER.extend(x.replace(' ', '.') for x in subprocess.run(['bash', '-c', 'shuf --random-source=<(yes 28)'], input=a, capture_output=True, text=True, check=True).stdout.split('\n') if x)
    return ORDER
def timeleft(L, W, M, slow=()):
    """[low, high] in seconds, or None.  One end: parts left / parts per hour.  The other: worker-hours left / workers, where a part costs
    (time of finished parts + time spent on those in progress) / finished parts, so that slow parts in progress count.  10% on top of the high end.
    Parts that are taken apart (slow) are left out."""
    now = time.time(); run = [(p[3], p[1]) for p in W] + [('12+', b[1]) for m in M for b in m['busy'] if not b[2] and m['silent'] < 180]; left = sum(int(p) for _, p in L) - len(seen) - len(slow)
    r = sum(v[0] > now - 1200 for v in seen.values())
    if left <= 0 or not run or r < 20: return None
    work = 0
    for n, p in L:
        S = [v for f, v in seen.items() if f.rsplit('.', 2)[0] == n]; e = sum(s for k, s in run if k == n)
        mean = (sum(v[5] for v in S) + e) / len(S) if S else max(4 * 3600, 2 * e)                                 # nothing finished yet: a guess of 4 hours
        work += max(0, mean * (int(p) - len(S) - sum(('.' in x and x.split('.')[0] or '12+') == n for x in slow)) - e)
    a, b = left * 1200 / r, work / len(run); return [min(a, b), 1.1 * max(a, b)]
splitdone = {}                                             # finished ones, read once
splitlast = [0, []]
def herecases():
    """what the splitter runs on this machine: (name, seconds, MB), longest first"""
    L = []
    for l in subprocess.run(['ps', '-eo', 'etimes,rss,args'], capture_output=True, text=True).stdout.split('\n'):
        x = l.split(None, 2)
        if len(x) == 3 and '-f ' in x[2] and re.match(r'\S*/?kb\.cube ', x[2]): L.append((re.search(r'-f (\S+)', x[2])[1].split('/')[-1].replace('.st', ''), int(x[0]), int(x[1]) // 1024))
    return sorted(L, key=lambda x: -x[1])
def slowwork(sp):
    """work on the slow parts, from ../progress.log (progress.py): CPU hours done, CPU hours left (a guess), CPU hours per hour in the last two hours, seconds left [low, high], bars per half hour [start, hours, parts finished].
    Left: a part in progress costs its time so far / its share; one that has yet to start the mean of the finished ones of its kind (11 bases, or 12 and more).
    The margin is 1 + 1/sqrt(finished parts with 12 bases and more), so it shrinks as more of them are done."""
    now = time.time(); P = []
    for l in read('../progress.log').splitlines():
        try: P.append(json.loads(l))
        except ValueError: pass
    P.append([now, sp]); top = {}; T = []                   # top: the time of a part never goes down (when it is finished only the time on this machine is reported)
    for t, S in P:
        for x in S: top[x[0]] = max(top.get(x[0], 0), x[4])
        T.append((t, sum(top.values()) / 3600, sum(x[6] for x in S)))
    if len(T) < 3 or T[-1][0] - T[0][0] < 3600: return None
    kind = lambda x: '.' in x[0]; F = {k: [top[x[0]] / 3600 for x in sp if x[6] and kind(x) == k] for k in (True, False)}; left = 0
    for x in sp:
        m = sum(F[kind(x)]) / len(F[kind(x)]) if F[kind(x)] else 10.; h = top[x[0]] / 3600
        if not x[6]: left += h * (1 - x[5]) / x[5] if (x[5] or 0) > .1 and x[3] > 5 else m
    a = min(T, key=lambda v: abs(v[0] - now + 7200)); pace = (T[-1][1] - a[1]) / max(1, T[-1][0] - a[0]) * 3600; g = 1 + max(1, len(F[False])) ** -.5; B = []
    at = lambda t: next((v for v in reversed(T) if v[0] <= t + 60), T[0]); t = T[0][0]
    while t < now - 60: u, v = at(t), at(min(now, t + 1800)); B.append([t, round(v[1] - u[1], 2), v[2] - u[2]]); t += 1800
    return {'done': T[-1][1], 'left': left, 'pace': pace, 'eta': [left / g / pace * 3600, left * g / pace * 3600] if pace > 1 and left else None, 'bars': B}
def splits():
    if time.time() - splitlast[0] > 5: splitlast[1] = readsplits(); splitlast[0] = time.time()
    return splitlast[1]
def readsplits():
    """parts over the time limit, taken apart by ../split/hard.py: [part, structures, decided, cases done, CPU seconds, share of the slowest open structure, all done]"""
    D = R + '/../split/'; o = []; logs = {}
    for q in os.listdir(D):                                # tens of thousands of files: once through, not once for every part
        if q.endswith('.log') and '_' in q: a, b = q[:-4].rsplit('_', 1); b.isdigit() and logs.setdefault(a, set()).add(int(b))
    for f in sorted(os.listdir(R + '/res')):
        if not f.endswith('.tries') or f[:-6] + '.rec' in seen or 'result=timeout' not in read('res/' + f): continue
        p = f[:-6]
        if p in splitdone: o.append(splitdone[p]); continue
        n = len(read('../split/' + p + '.parts').splitlines()); cases = 0; chunked = {k for l in read('../split/' + p + '.chunks').splitlines() if l.endswith(' .') for k in map(int, l.split()[3].split(','))}; ok = len(chunked); cpu = 0.; share = None
        for k in sorted(logs.get(p, set()) - chunked):
            q = '../split/%s_%d' % (p, k); fin = ' COMPLETE:' in read(q + '.res'); ok += fin; S = {}; C = []; cut = 0     # cut: time spent on cases that were stopped and split again
            for l in read(q + '.log').splitlines():
                x = l.split(); c = () if len(x) < 2 or x[1] == '*' else tuple(x[1].split(','))
                if x and x[0] == 'SPLIT' and c: cut += 300 * 2 ** min(4, sum(z[0] == '+' for z in c))
                if x and x[-1] == '.': S.__setitem__(c, len(x[3].split(',')) + 1) if x[0] == 'SPLIT' else C.append((c, float(x[2])))
            cases += len(C); m = re.search(r'CPU (\d+) s', read(q + '.res')); cpu += float(m[1]) if m else sum(t for _, t in C) + cut
            if not fin and (C or S):                           # every split shares its weight equally among its cases
                w = 0.
                for c, _ in C:
                    y = 1.
                    for j in range(len(c)): y /= S.get(c[:j], 1)
                    w += y
                share = w if share is None else min(share, w)
        o.append([p.replace('12+.', ''), n, ok, cases, cpu, share, os.path.exists(D + p + '.done')])
        if o[-1][-1]: splitdone[p] = o[-1]
    return sorted(o, key=lambda x: (2 if x[6] else 0 if x[1] else 1, -(x[5] or 0), '.' not in x[0], float(x[0])))      # at work (furthest first), waiting, done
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
    sp = splits()
    macs = [dict(name=w, busy=v['busy'], incases=v.get('incases', []), cases=v.get('cases', 0), blocked=v['blocked'], done=v['done'], checked=v['checked'], structures=v['structures'], candidates=v['candidates'], silent=now - v['seen'], speed=v['here'] / v['cpu'] if v.get('cpu') else None,
        perhour=3 * sum(x[4] == w and x[0] > now - 1200 for x in V)) for w, v in sorted(M.items(), key=lambda x: (x[0].endswith('-cases'), x[0])) if v['done'] or v['checked'] or v['busy'] or v['blocked'] or v.get('incases')]
    O = order(); pos = {p: k for k, p in enumerate(O)}; who = {m['name']: str(k + 1) for k, m in enumerate(macs)}; Z = ['.'] * len(O)
    for w in W: Z[pos['%s.%d' % (w[3], w[0])]] = 'w'
    for m in macs:
        for b in m['busy']:
            if not b[2]: Z[pos['12+.%d' % b[0]]] = 'w'
    for x in sp: Z[pos[x[0] if '.' in x[0] else '12+.' + x[0]]] = 's'
    for f, v in seen.items(): Z[pos[f[:-4]]] = 'c' if v[2] else who.get(v[4], '0' if not v[4] else '9')
    ev = [[v[0], 'part %s: %s candidates' % (f[:-4].replace('12+.', ''), format(v[2], ',')), v[4]] for f, v in seen.items() if v[2]] + [[v[0], 'part %s finished after %s' % (f[:-4].replace('12+.', ''), hms(v[5])), v[4]] for f, v in seen.items() if v[5] >= 1800 and not v[2]]
    for x in re.finditer(r'^(\S+ \S+)\n((?:(?!\d{4}-).*\n)*?)ruled out now (\d+), open (\d+)', read('../cand/auto.log'), re.M):
        if int(x[3]) + int(x[4]): ev.append([time.mktime(time.strptime(x[1], '%Y-%m-%d %H:%M:%S')), '%s candidates ruled out%s' % (format(int(x[3]), ','), ', %s OPEN' % x[4] if x[4] != '0' else ''), 'test'])
    fail = sum('result=fail' in l for l in T); alive = bool(pg) and subprocess.run(['pgrep', '-g', pg], capture_output=True).returncode == 0; al = []
    if op: al.append('%d candidate%s that neither test rules out' % (op, 's' if op > 1 else ''))
    if fail: al.append('%d failed tries' % fail)
    al += ['%s is blocked: %s' % (m['name'], m['blocked']) for m in macs if m['blocked']]
    away = sum(not b[2] for m in macs for b in m['busy']); rest = N - len(V) - len(sp); slow = [x[0] for x in sp if not x[6]]; splitter = subprocess.run(['pgrep', '-f', '^python3 hard2.py'], capture_output=True).returncode == 0
    if not alive and rest > away: al.append('the run on the main machine has stopped')
    if slow and not splitter: al.append('nothing works on the slow parts: hard2.py has stopped')
    alive = alive or bool(slow) and splitter
    if subprocess.run(['pgrep', '-f', 'cand/auto.sh'], capture_output=True).returncode and tot > out: al.append('the test of the candidates is not running')
    if re.search('NOT TESTED|Traceback', read('../cand/auto.now') + read('../cand/auto.err')): al.append('trouble in the test of the candidates')
    tt = sum(v[1] for v in base.values()) or 1; o28 = re.search(r'^N=28$', read('conf.sh'), re.M)
    return {'order': int((re.search(r'^N=(\d+)', read('conf.sh'), re.M) or [0, 0])[1]), 'alive': alive,
        'done': len(V) + sum(x[6] for x in sp), 'parts': N, 'start': t0, 'now': now, 'last': max([v[0] for v in V], default=0), 'structures': sum(v[1] for v in V), 'cpu': sum(v[3] for v in V) / 3600,
        'layers': [[n, sum(f.rsplit('.', 2)[0] == n for f in seen), int(p)] for n, p in L], 'perhour': len(r) * 3600 / h, 'sperhour': sum(v[1] for v in r) * 3600 / h,
        'bases': [[b, base.get(b, (0, 0))[0], base.get(b, (0, 0.))[1] / tt, KNOWN.get(b) if o28 else None, cand.get(b, 0)] for b in sorted(set(base) | set(cand))],
        'history': {'step': step, 'bars': [H.get(k, [0, 0]) for k in range(max(H, default=-1) + 1)] if min(H, default=0) >= 0 else []},
        'timeouts': sum('result=timeout' in l for l in T), 'failed': sum('result=fail' in l for l in T), 'cand': [tot, out, op], 'here': sorted(W, key=lambda x: -x[1]), 'herecases': herecases(),
        'split': sp, 'slowwork': slowwork(sp) if sp else None, 'splitters': sum(' ./kb.cube ' in ' ' + ' '.join(l.split()[2:]) and l.split()[2] == './kb.cube' for l in subprocess.run(['ps', '-eo', 'etimes=,rss=,args='], capture_output=True, text=True).stdout.splitlines() if len(l.split()) > 2), 'macs': macs, 'map': ''.join(Z), 'eta': timeleft(L, W, macs, [x[0] for x in sp]), 'alarms': al, 'events': sorted(ev, reverse=True)[:12], 'found': sorted([v[0], v[2]] for v in V if v[2]), 'hererate': 3 * sum(not v[4] and v[0] > now - 1200 for v in V)}
try:
    while __name__ == '__main__':
        s = show()
        print(('\033[H\033[2J' if '-w' in sys.argv and sys.stdout.isatty() else '') + s, flush=True)
        if '-w' not in sys.argv: break
        time.sleep(30)
except KeyboardInterrupt: print()
