"""Embeddability: numeric oracle (numemb) to guide, z3 (embed.py) to certify.
decide(g6) -> ('EMB', vecs_string)            z3 model (exact)
              ('UNEMB', 'n m edges')          z3-certified unembeddable subgraph
              ('NUMEMB', minsin)              numerically embeddable, z3 gave no verdict
              ('NUMUNEMB', 'n m edges')       numerically unembeddable core, z3 gave no verdict"""
import sys, multiprocessing
import embed
from numemb import numembed
from kslib import g6dec
def ind(n, edges, keep):
    return embed.induced(n, edges, keep)
def num_unemb(n, edges, tries):
    return numembed(n, edges, tries)[0] < 1e-4
def decide(g6, zt=20):
    n, edges = g6dec(g6)
    s, x = numembed(n, edges, 150)
    if s >= 1e-4:
        r, vecs = embed.check(n, edges, zt)
        if r == 'sat': return ('EMB', vecs)
        if r == 'unsat': raise RuntimeError('numeric/z3 contradiction ' + g6)
        return ('NUMEMB', repr(x.round(6).tolist()))
    r, _ = embed.check(n, edges, 3)
    if r == 'sat': raise RuntimeError('numeric/z3 contradiction (z3 sat) ' + g6)
    cert = r == 'unsat'
    keep = list(range(n))
    for v in range(n):
        trial = [w for w in keep if w != v]
        n2, e2 = ind(n, edges, trial)
        if cert:
            if embed.check(n2, e2, 2)[0] == 'unsat': keep = trial
        elif num_unemb(n2, e2, 25): keep = trial
    n2, e2 = ind(n, edges, keep)
    if len(keep) < n and not cert:
        if not num_unemb(n2, e2, 150): n2, e2 = n, edges
        elif embed.check(n2, e2, 3)[0] == 'unsat': cert = True
    return ('UNEMB' if cert else 'NUMUNEMB', embed.fmt(n2, e2))
def _d(g): 
    try: return decide(g)
    except Exception as ex: return ('ERROR', repr(ex))
def decide_many(g6s, jobs=4):
    with multiprocessing.pool.ThreadPool(jobs) as pool:
        return pool.map(_dsub, g6s)
def _dsub(g):
    import subprocess, ast
    out = subprocess.run([sys.executable, __file__, g], capture_output=True, text=True)
    try: return ast.literal_eval(out.stdout.strip().splitlines()[-1])
    except Exception: return ('ERROR', out.stderr[-300:])
if __name__ == '__main__':
    multiprocessing.set_start_method('fork')
    import multiprocessing.pool
    print(repr(_d(sys.argv[1])))
else:
    import multiprocessing.pool
