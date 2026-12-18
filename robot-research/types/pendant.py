import subprocess, random
from kslib import *
def test(n, edges):
    a = adjm(n, edges); cnt = 0
    full = set(colourings(n, edges))
    for v in range(n):
        # G - v, relabel: keep labels, v isolated then drop its bit
        e2 = [(x,y) for x,y in edges if v not in (x,y)]
        # colourings of G-v: compute on n vertices with v isolated, keep those with v=0
        sub = [T for T in colourings(n, e2) if not T>>v&1]
        nb = [w for w in range(n) if a[v]>>w&1]
        tris = [(x,y) for x in nb for y in nb if x<y and a[x]>>y&1]
        restr = set(T & ~(1<<v) for T in full)
        pred = set()
        for T in sub:
            allzero = all(not T>>w&1 for w in nb)
            tri_ok = all((T>>x&1) or (T>>y&1) for x,y in tris)
            if allzero or tri_ok: pred.add(T)
            # uniqueness of extension
            ext = [c for c in (0,1) if (T|(c<<v)) in full]
            assert len(ext) == (1 if (allzero != tri_ok) else (2 if allzero else 0)), (edges, v, T)
            if len(tris) == 1:   # the special case of the task
                x,y = tris[0]; xs = [w for w in nb if w not in (x,y)]
                sp = (T>>x&1) or (T>>y&1) or all(not T>>w&1 for w in xs)
                assert sp == (allzero or tri_ok)
        assert pred == restr, (edges, v)
        cnt += 1
    return cnt
tot = 0
for n in range(1, 8):
    for g in subprocess.run(['nauty-geng', str(n)], capture_output=True, text=True).stdout.split():
        tot += test(*g6dec(g))
print('exhaustive n<=7:', tot, 'vertex deletions ok')
random.seed(1); tot = 0
for it in range(3000):
    n = random.randint(8, 12); p = random.uniform(0.15, 0.5)
    edges = [(i,j) for i in range(n) for j in range(i+1,n) if random.random() < p]
    tot += test(n, edges)
print('random n=8..12:', tot, 'ok')
