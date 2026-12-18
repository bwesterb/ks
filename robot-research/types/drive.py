#!/usr/bin/env python3
"""Minimum order N(F) of an embeddable graph with k boundary vertices of adjacency
pattern adj whose type avoids the pattern set F  (version (S)).
usage: drive.py k adj nmax [--nolib] [--exhaustive] [--nmin N]"""
import sys, subprocess, itertools, json, os, time
from kslib import *
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = '/tmp/claude-1016/s/944439037767/scratchpad/w/lib26.txt'
XLIB = os.path.join(HERE, 'xlib.txt')
NLIB = os.path.join(HERE, 'nlib.txt')
import emb2, multiprocessing
multiprocessing.set_start_method("fork")
T_START = time.time()
BUDGET = float(sys.argv[sys.argv.index('--budget') + 1]) if '--budget' in sys.argv else 1e9
k, adj, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
nolib = '--nolib' in sys.argv
exhaustive = '--exhaustive' in sys.argv
tag = 'k%da%d%s' % (k, adj, '-nolib' if nolib else '')
LOG = open(os.path.join(HERE, 'log-%s.txt' % tag), 'a')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s); sys.stdout.flush(); LOG.write(s + '\n'); LOG.flush()
def pb(i, j): return 0 if (i, j) == (0, 1) else 1 if (i, j) == (0, 2) else 2
pairs = [(i, j) for i in range(k) for j in range(i+1, k)]
def feasible(p):
    for i, j in pairs:
        if adj >> pb(i, j) & 1 and p >> i & 1 and p >> j & 1: return False
    if k == 3 and adj == 7 and p == 0: return False
    return True
FEAS = [p for p in range(1 << k) if feasible(p)]
FULL = sum(1 << p for p in FEAS)
perms = []
for pi in itertools.permutations(range(k)):
    a2 = 0
    for i, j in pairs:
        if adj >> pb(i, j) & 1:
            x, y = sorted((pi[i], pi[j])); a2 |= 1 << pb(x, y)
    if a2 == adj: perms.append(pi)
def pact(pi, p): return sum((p >> i & 1) << pi[i] for i in range(k))
def sact(pi, S): return sum(1 << pact(pi, p) for p in range(1 << k) if S >> p & 1)
def canon(F): return min(sact(pi, F) for pi in perms)
ALLF = [F for F in range(1, 1 << (1 << k)) if F & ~FULL == 0]
def run_kst(n, F, cap):
    libs = [] if nolib else ['-l', LIB] + sum((['-l', f] for f in (XLIB, NLIB) if os.path.exists(f) and os.path.getsize(f)), [])
    base = [os.path.join(HERE, 'kst'), str(n), '-k', str(k), '-A', str(adj), '-F', str(F), '-m', str(cap)] + libs
    parts = 1 if n < 19 else 16
    procs, outs = [], []
    idx = 0
    running = []
    res = []
    while idx < parts or running:
        while idx < parts and len(running) < 2:
            running.append(subprocess.Popen(base + (['-p', '%d/%d' % (idx, parts)] if parts > 1 else []), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)); idx += 1
        p = running.pop(0)
        out, _ = p.communicate()
        if p.returncode != 0: raise RuntimeError('kst failed')
        res += [l.split() for l in out.splitlines() if l.startswith('CAND')]
    return [(tuple(map(int, w[1].split(','))), w[2]) for w in res]
def check_witness(g6, b, F):
    n, edges = g6dec(g6)
    assert squarefree(n, edges)
    a = adjm(n, edges)
    for i, j in pairs: assert (a[b[i]] >> b[j] & 1) == (adj >> pb(i, j) & 1)
    T = typ(n, edges, b)
    assert T & F == 0, (g6, b, T, F)
    return T
def numscreen(g6):
    from numemb import numembed
    import embed
    n, edges = g6dec(g6)
    for seed, tries in ((0, 30), (1, 90)):
        s, x = numembed(n, edges, tries, seed=seed)
        if s >= 1e-4: return ('E', repr(x.round(6).tolist()))
    keep = list(range(n))
    for v in range(n):
        trial = [w for w in keep if w != v]
        if numembed(*embed.induced(n, edges, trial), 20)[0] < 1e-4: keep = trial
    n2, e2 = embed.induced(n, edges, keep)
    if len(keep) < n and numembed(n2, e2, 100, seed=2)[0] >= 1e-4: n2, e2 = n, edges
    return ('U', embed.fmt(n2, e2))
POOL = None
def search(n, F):
    """returns ('yes', g6, b, T, cert) or ('no',) or ('unknown', ...)"""
    global POOL
    import multiprocessing, embed
    if POOL is None and not nolib: POOL = multiprocessing.Pool(2)
    while True:
        cands = run_kst(n, F, 1 if nolib else 30)
        if not cands: return ('no',)
        if nolib:
            b, g6 = cands[0]
            return ('yes', g6, b, check_witness(g6, b, F), None)
        seen = {}
        for b, g6 in cands: seen.setdefault(g6, b)
        gl = list(seen)
        out = POOL.map(numscreen, gl)
        emb = [(g6, r[1]) for g6, r in zip(gl, out) if r[0] == 'E']
        if emb:
            res = None
            for g6, x in emb[:4]:
                nn, ee = g6dec(g6)
                r, vecs = embed.check(nn, ee, 30)
                if r == 'unsat':
                    log('  note: numerically embeddable but z3 unsat (numeric artefact):', g6)
                    with open(XLIB, 'a') as f: f.write(embed.fmt(nn, ee) + '\n')
                    continue
                res = ('yes', g6, seen[g6], check_witness(g6, seen[g6], F), ('EMB', vecs) if r == 'sat' else ('NUMEMB', x))
                if r == 'sat': break
            if res: return res
            continue
        with open(NLIB, 'a') as f:
            for r in out: f.write(r[1] + '\n')
        with open(os.path.join(HERE, 'numunemb.txt'), 'a') as f:
            for g6 in gl: f.write(g6 + '\n')
        if time.time() - T_START > BUDGET: return ('unknown', 'budget')
RES = os.path.join(HERE, 'res-%s.json' % tag)
st = json.load(open(RES)) if os.path.exists(RES) else {'real': {}, 'lb': {}, 'unk': {}, 'done': 0}
real, lb, unk = st['real'], st['lb'], st['unk']   # keys str(F)
def mark(n, g6, b, T, vecs):
    for pi in perms:
        T2 = sact(pi, T); b2 = [0] * k
        for i in range(k): b2[pi[i]] = b[i]
        for F in ALLF:
            if F & T2 == 0 and str(F) not in real:
                real[str(F)] = [n, g6, b2, T2, vecs]
for n in range(st['done'] + 1, nmax + 1):
    t0 = time.time(); nrun = 0
    for F in sorted(ALLF, key=lambda F: bin(F).count('1')):
        if str(F) in real: continue
        if not exhaustive:
            if canon(F) != F:
                continue
            # a proper subset not realisable at order <= n ?
            blocked = False
            for p in FEAS:
                if F >> p & 1 and F != 1 << p:
                    G = F & ~(1 << p)
                    if str(G) not in real and str(canon(G)) not in real:  # all F processed in size order
                        blocked = True; break
            if blocked:
                if str(F) not in unk: lb[str(F)] = n
                continue
        if str(F) in unk: continue
        t1 = time.time()
        r = search(n, F); nrun += 1
        if r[0] == 'yes':
            log('n=%d F=%s REALISED %s b=%s type=%s (%.1fs)' % (n, tstr(F, k), r[1], r[2], tstr(r[3], k), time.time() - t1))
            mark(n, r[1], list(r[2]), r[3], r[4])
        elif r[0] == 'no':
            lb[str(F)] = n
            if time.time() - t1 > 5: log('n=%d F=%s none (%.1fs)' % (n, tstr(F, k), time.time() - t1))
        else:
            unk[str(F)] = [n, r[1]]
            log('n=%d F=%s UNKNOWN %s' % (n, tstr(F, k), r[1]))
    if time.time() - T_START > BUDGET: log('budget exhausted during order', n); break
    st['done'] = n
    json.dump(st, open(RES, 'w'))
    log('order %d done: %d searches, %.1fs' % (n, nrun, time.time() - t0))
