#!/usr/bin/env python3
"""deep.py [-t SECONDS] < graphs.g6 : for graphs where the default plan needs three or more
parameters.  Enumerates all "two-parameter closures": a triangle, a neighbour v1 of the triangle,
everything determined by cross products, a second vertex v2 with one determined neighbour,
everything determined again.  Each closure is an induced subgraph whose embeddings have two
parameters, which lazy.find decides quickly.  The first unembeddable closure gives the obstruction;
it is then confirmed by embed.check.  Output like oracle: UNEMB how g6 | obstruction / UNKNOWN g6."""
import sys, time, multiprocessing
import embed, lazy, oracle

def closure(adj, done):
    done = set(done); ch = True
    while ch:
        ch = False
        for v in range(len(adj)):
            if v not in done and len(adj[v] & done) >= 2: done.add(v); ch = True
    return done

def closures(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    seen = {}
    for base in oracle.bases_of(n, edges):
        c0 = closure(adj, base)
        for v1 in range(n):
            if v1 in c0 or not (adj[v1] & c0): continue
            c1 = closure(adj, c0 | {v1})
            for v2 in range(n):
                if v2 in c1 or not (adj[v2] & c1): continue
                c2 = frozenset(closure(adj, c1 | {v2}))
                seen.setdefault(c2, (base, v1, v2))
    return sorted(seen.items(), key=lambda x: -len(x[0]))

def _find(q, n, edges, to, b, forced):
    q.put(lazy.find(n, edges, to, base=b, forced=forced))

def deep(line, budget=120, to=3):
    n, edges = embed.parse(line)
    t0 = time.time(); cl = closures(n, edges); tried = 0
    for c, (base, v1, v2) in cl:
        if time.time() - t0 > budget: break
        keep = sorted(c); idx = {v: i for i, v in enumerate(keep)}
        sub = sorted((idx[a], idx[b]) for a, b in edges if a in idx and b in idx)
        q = multiprocessing.Queue()
        p = multiprocessing.Process(target=_find, args=(q, len(keep), sub, to, tuple(sorted(idx[x] for x in base)), [idx[v1], idx[v2]]))
        p.start()
        try: r = q.get(timeout=to + 1.5)
        except Exception: r = ('unknown', None, 'hard')
        if p.is_alive(): p.kill()
        p.join(); tried += 1
        if r[0] == 'unsat':
            g = lazy.relabel(*r[1])
            how = 'embed' if embed.check(g[0], g[1], 10)[0] == 'unsat' else 'lazy'
            return 'UNEMB %s %s | %s' % (how, line.split()[-1], embed.fmt(*g)), 'closures=%d tried=%d size=%d t=%.0f' % (len(cl), tried, len(c), time.time() - t0)
    return 'UNKNOWN ' + line.split()[-1], 'closures=%d tried=%d t=%.0f' % (len(cl), tried, time.time() - t0)

if __name__ == '__main__':
    multiprocessing.set_start_method('fork')
    budget = int(sys.argv[sys.argv.index('-t') + 1]) if '-t' in sys.argv else 120
    for line in sys.stdin:
        if not line.strip(): continue
        r, info = deep(line, budget)
        print(r, flush=True); print(info, file=sys.stderr, flush=True)
