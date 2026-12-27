#!/usr/bin/env python3
"""test.py [PROCS] : test every candidate of ../run that has no verdict yet.  verdicts.txt: graph6, verdict, method.
A graph that contains a non-embeddable graph is not embeddable.  So: look for the known cores (cores.g6, each refuted by the sign
test) in every new candidate (tools/contain); take a few of those without one, shrink each to a new core (tools/core.py), and again.
What the sign test cannot refute goes to the sine relations (cert.py of round 19); what is left is printed as OPEN.
Control: no core may occur in tools/real.g6 (graphs of real directions)."""
import fcntl, glob, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.expanduser('~/ks-results/'); W = H + 'order28/cand/'; os.chdir(W); P = int(sys.argv[1]) if len(sys.argv) > 1 else 3
lock = open('test.lock', 'w'); fcntl.flock(lock, fcntl.LOCK_EX)
V = dict(l.split()[:2] for l in open('verdicts.txt')) if os.path.exists('verdicts.txt') else {}
C = {l.split()[1] for f in glob.glob('../run/res/*.out') + glob.glob('../remote/res/*.out') + glob.glob('../split/1[0-9]*.cand') for l in open(f) if l.startswith('CAND ') and l.endswith('\n')}
new = sorted(C - set(V)); print('candidates %d, new %d' % (len(C), len(new)), flush=True)
def sign(L):
    r = subprocess.run(['nice', H + 'order27/bin/signtest'], input='\n'.join(L) + '\n', capture_output=True, text=True).stdout
    return [(L[int(i)], v) for v, i in re.findall(r'^(UNSAT|SAT) (\d+) n=', r, re.M)]
def edges(g):
    n = ord(g[0]) - 63; b = [(ord(x) - 63) >> k & 1 for x in g[1:] for k in range(5, -1, -1)]; i = 0; E = []
    for v in range(1, n):
        for u in range(v):
            if b[i]: E.append((u, v))
            i += 1
    return n, E
def sines(g):
    n, E = edges(g)
    with tempfile.TemporaryDirectory() as d:
        open(d + '/g', 'w').write('x %d %d ' % (n, len(E)) + ' '.join('%d %d' % e for e in E) + '\n')
        r = subprocess.run(['timeout', '120', 'python3', 'cert.py', d + '/g', d + '/c'], cwd=H + 'agents/round19/G1', capture_output=True, text=True)
        return ' CERT ' in r.stdout

def contain(L):
    if not os.path.exists('cores.g6') or not L: return {}
    r = subprocess.run(['nice', 'tools/contain', 'cores.g6'], input='\n'.join(L) + '\n', capture_output=True, text=True, check=True).stdout
    d = dict(l.split() for l in r.splitlines()); assert set(d) == set(L); return d
def core(g): return subprocess.run(['nice', 'python3', 'tools/core.py', g], capture_output=True, text=True).stdout.split()
real = open('tools/real.g6').read().split(); done = 0; openg = []; k = 0; T = __import__('time').time()
with ThreadPoolExecutor(P) as ex, open('verdicts.txt', 'a') as out:
    while new:
        if any(v != '-' for v in contain(real).values()): sys.exit('NOT TESTED: a core occurs in a real system')
        d = contain(new)
        for g in new:
            if d.get(g, '-') != '-': out.write('%s OUT core:%s\n' % (g, d[g])); done += 1
        out.flush(); new = [g for g in new if d.get(g, '-') == '-']
        if not new: break
        gain = k - len(new); k = len(new)
        if len(new) < 40 * P or 0 < gain < 200 * P / 5:       # few or all different: a core costs as much as 20 to 40 single tests
            L = [new[i:i + 10] for i in range(0, len(new), 10)]
            for A, R in zip(L, ex.map(sign, L)):
                for g, v in R:
                    if v == 'UNSAT': out.write(g + ' OUT sign\n'); done += 1
                    elif sines(g): out.write(g + ' OUT sines\n'); done += 1; print('passed the sign test, out by sines:', g, flush=True)
                    else: openg.append(g); print('OPEN', g, flush=True)
                out.flush()
                if len(R) != len(A): print('NOT TESTED', len(A) - len(R), flush=True)
            break
        pick = random.sample(new, min(len(new), 2 * P)); add = []
        for g, r in zip(pick, ex.map(core, pick)):
            if len(r) == 2 and r[0] == 'CORE': add.append(r[1])
            elif r == ['SAT']:
                new.remove(g)
                if sines(g): out.write(g + ' OUT sines\n'); done += 1; print('passed the sign test, out by sines:', g, flush=True)
                else: openg.append(g); print('OPEN', g, flush=True)
            else: print('NOT TESTED', g, r, flush=True); new.remove(g)
        with open('cores.g6', 'a') as o: o.write(''.join(x + '\n' for x in dict.fromkeys(add)))
        print('%4.0f s: %d left, %d new cores' % (__import__('time').time() - T, len(new), len(set(add))), flush=True)
print('ruled out now %d, open %d' % (done, len(openg)))
