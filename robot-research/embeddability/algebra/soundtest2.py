"""soundtest2.py GRAPHS NTRIALS SEED: positive controls with >=3 parameters.  From each graph delete random
edges (keeping one triangle... whatever remains) until Levenberg-Marquardt finds a numerical embedding with
clearly non-parallel vectors (residual<1e-20, mincross>1e-3); the graph is then (numerically) embeddable and
decide.py must NOT answer UNEMB."""
import sys, random, os, collections
import numpy as np
import ksalg, decide, numlm
rnd = random.Random(int(sys.argv[3])); rng = np.random.default_rng(int(sys.argv[3]))
lines = [l for l in open(sys.argv[1]) if l.strip()]
os.makedirs('out_sound2', exist_ok=True)
c = collections.Counter()
for t in range(int(sys.argv[2])):
    line = rnd.choice(lines); n, edges = ksalg.parse(line)
    edges = list(edges); found = None
    while len(edges) > n and not found:
        for _ in range(rnd.choice([1, 1, 2])): edges.remove(rnd.choice(edges))
        if not ksalg.best_bases(n, edges, 1): break
        for s in range(8):
            f, X = numlm.solve(n, edges, rng)
            if f < 1e-20 and numlm.mincross(X) > 1e-3: found = True; break
    if not found: c['no-emb-found'] += 1; continue
    l2 = decide.fmt(n, edges)
    r, info = decide.decide(t, l2, 'out_sound2', 30, 1)
    npar = info.split('npar=')[1][0] if 'npar=' in info else '?'
    c[(r, 'npar=' + npar)] += 1
    print(r, len(edges), info[:160], flush=True)
    if r in ('UNEMB', 'RRONLY'): print('SOUNDNESS BUG', l2, flush=True)
print(sorted(c.items(), key=str))
