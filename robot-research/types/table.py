import json, sys, itertools, os
from kslib import *
def pb(i, j): return 0 if (i, j) == (0, 1) else 1 if (i, j) == (0, 2) else 2
names = {(1,0):'single vertex',(2,0):'non-adjacent pair',(2,1):'adjacent pair',(3,0):'independent triple',(3,1):'triple with one edge v0v1',(3,3):'path v1-v0-v2',(3,7):'triangle'}
LB1 = {1: int(sys.argv[1]), 0: json.load(open('res-k1a0.json'))['done'] + 1}
print('LB1 (fixed colour c needs at least LB1[c] vertices):', LB1)
for (k, adj) in [(1,0),(2,0),(2,1),(3,7),(3,3),(3,1),(3,0)]:
    fn = 'res-k%da%d.json' % (k, adj)
    if not os.path.exists(fn): continue
    st = json.load(open(fn)); real = st['real']; done = st['done']
    pairs = [(i, j) for i in range(k) for j in range(i+1, k)]
    def feasible(p):
        for i, j in pairs:
            if adj >> pb(i, j) & 1 and p >> i & 1 and p >> j & 1: return False
        return not (k == 3 and adj == 7 and p == 0)
    FEAS = [p for p in range(1 << k) if feasible(p)]; FULL = sum(1 << p for p in FEAS)
    perms = []
    for pi in itertools.permutations(range(k)):
        a2 = 0
        for i, j in pairs:
            if adj >> pb(i, j) & 1:
                x, y = sorted((pi[i], pi[j])); a2 |= 1 << pb(x, y)
        if a2 == adj: perms.append(pi)
    def sact(pi, S): return sum(1 << sum((p >> i & 1) << pi[i] for i in range(k)) for p in range(1 << k) if S >> p & 1)
    def canon(F): return min(sact(pi, F) for pi in perms)
    ALLF = [F for F in range(1, 1 << (1 << k)) if F & ~FULL == 0]
    N = {F: (real[str(F)][0] if str(F) in real else None) for F in ALLF}
    print('\n=== k=%d, %s (adj=%d): complete through order %d; feasible patterns %s; unknown: %s' % (k, names[(k,adj)], adj, done, tstr(FULL, k), st['unk']))
    for n in range(1, done + 1):
        Fs = [F for F in ALLF if N[F] is not None and N[F] <= n]
        maxl = [F for F in Fs if N[F] == n and not any(G != F and G & F == F for G in Fs)]
        for F in sorted(set(canon(F) for F in maxl)):
            # is the minimal type new (not a superset of an earlier minimal type)?
            w = real[str(F)]
            print('  order %2d: type subset of %-28s (avoid F=%s)  witness %s b=%s exact type %s [%s]' % (n, tstr(FULL & ~F, k), tstr(F, k), w[1], w[2], tstr(w[3], k), w[4][0] if w[4] else '-'))
    un = [F for F in ALLF if N[F] is None]
    minun = sorted(set(canon(F) for F in un if not any(G != F and G & F == G and N[G] is None for G in ALLF)))
    print('  minimal F with N(F) > %d: %s' % (done, ' '.join(tstr(F, k) for F in minun)))
    def LB(F):
        if N[F] is not None: return N[F]
        b = done + 1
        T = FULL & ~F
        for i in range(k):
            for c in (0, 1):
                if all((p >> i & 1) == c for p in FEAS if T >> p & 1): b = max(b, LB1[c])
        return b
    best = min(((LB(F) + LB(FULL & ~F) - k), F) for F in ALLF if F != FULL)
    print('  separator bound: n >= min_F N(F)+N(F^c)-%d >= %d (attained e.g. F=%s: %d + >=%d)' % (k, best[0], tstr(best[1], k), LB(best[1]), LB(FULL & ~best[1])))
    # by small side size a: the other side must have at least ...
    line = []; prev = None
    for a in range(1, done + 1):
        c = [LB(FULL & ~F) for F in ALLF if F != FULL and N[F] is not None and N[F] <= a]
        cur = min(c) if c else None
        if cur != prev: line.append('a>=%d: other side >= %s' % (a, cur))
        prev = cur
    print('  smaller side a (a <= %d), bound on the other side: ' % done + '; '.join(line) + '; a > %d: not excluded below %d' % (done, done + 1))
