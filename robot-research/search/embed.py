#!/usr/bin/env python3
""" Exact embeddability test with z3, and reduction to a minimal
    unembeddable subgraph.

    A graph is embeddable if its vertices can be mapped to pairwise
    non-parallel non-zero vectors in R^3 with adjacent vertices orthogonal.

    We fix a triangle (or else an edge) to the standard basis and express
    as many of the other vectors as possible as cross products of earlier
    ones.  A vector with only one earlier neighbour u gets two parameters:
    it is s (u x a) + t (u x (u x a)) for a fixed a not parallel to u.
    The remaining orthogonalities and the non-parallel conditions are
    polynomial constraints in the few parameters, which z3 decides.

    z3 can be slow on a large graph that has a small unembeddable subgraph.
    So if z3 does not answer quickly, we try subgraphs: balls around
    vertices and edges, and vertex-deleted subgraphs.

    Usage: embed.py [-m] [-t SECONDS] [-j JOBS] < graphs
       -m   reduce to a minimal unembeddable subgraph
       -t   time limit for z3 per (sub)graph (default 20)
       -j   number of graphs to handle in parallel
    Input lines are graph6 (optionally prefixed by a word such as CAND) or
    "n m a-b c-d ..." edge lists.  Output lines are

       UNEMB <input> | n m a-b c-d ...   the (sub)graph n m a-b ... of the
                                         input was proven unembeddable
       EMB   <input> | <vectors>         embeddable (!)
       UNKNOWN <input>                   z3 timed out
"""

import itertools
import multiprocessing
import sys

import z3


def parse(line):
    w = line.split()
    if len(w) >= 3 and w[0].isdigit():
        return int(w[0]), [tuple(map(int, e.split('-'))) for e in w[2:]]
    s = w[-1]
    n = ord(s[0]) - 63
    bits = []
    for c in s[1:]:
        x = ord(c) - 63
        bits += [(x >> i) & 1 for i in range(5, -1, -1)]
    edges, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def fmt(n, edges):
    return '%d %d %s' % (n, len(edges),
                         ' '.join('%d-%d' % e for e in sorted(edges)))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


E = ((z3.RealVal(1), z3.RealVal(0), z3.RealVal(0)),
     (z3.RealVal(0), z3.RealVal(1), z3.RealVal(0)),
     (z3.RealVal(0), z3.RealVal(0), z3.RealVal(1)))


def plan(n, adj, base):
    """ Order in which to assign vectors, starting from base.  Returns
        list of (v, kind, parents) and the number of parameters. """
    done = list(base)
    steps = []
    nparam = 0
    todo = set(range(n)) - set(base)
    while todo:
        # vertices with two assigned neighbours are determined
        best = None
        for v in todo:
            k = len(adj[v] & set(done))
            if k >= 2:
                best = v
                break
        if best is not None:
            ps = [u for u in done if u in adj[best]]
            steps.append((best, 'cross', ps))
        else:
            cands = [v for v in todo if adj[v] & set(done)]
            if cands:
                # prefer the vertex that will determine most others
                def gain(v):
                    return (sum(1 for w in adj[v] & todo
                                if adj[w] & set(done)), len(adj[v] & todo))
                best = max(cands, key=gain)
                u = next(u for u in done if u in adj[best])
                steps.append((best, 'perp', [u]))
                nparam += 2
            else:
                best = min(todo)
                steps.append((best, 'free', []))
                nparam += 3
        done.append(best)
        todo.discard(best)
    return steps, nparam


def embeddable(n, edges, timeout=60):
    """ Returns ('unsat', None), ('sat', vectors) or ('unknown', None). """
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    if not edges:
        return 'sat', None
    # candidate bases: triangles, otherwise edges
    bases = [(a, b, c) for a, b in edges for c in adj[a] & adj[b] if c > b]
    if not bases:
        bases = edges
    best = min(bases, key=lambda b: plan(n, adj, b)[1])
    steps, _ = plan(n, adj, best)

    s = z3.Solver()
    s.set('timeout', timeout * 1000)
    vec = {}
    for i, v in enumerate(best):
        vec[v] = E[i]
    cnt = 0
    inbase = set(best)
    for v, kind, ps in steps:
        if kind == 'cross':
            vec[v] = tuple(z3.simplify(c) for c in cross(vec[ps[0]],
                                                         vec[ps[1]]))
            for u in ps[2:]:
                s.add(dot(vec[v], vec[u]) == 0)
        elif kind == 'perp':
            u = ps[0]
            p, q = z3.Real('s%d' % cnt), z3.Real('t%d' % cnt)
            cnt += 1
            # a: a base vector not parallel to u
            a = E[1] if u == best[0] else E[0]
            w1 = cross(vec[u], a)
            w2 = cross(vec[u], w1)
            if len(best) == 3 and u in inbase:
                # v is not parallel to the other two base vectors, so both
                # coefficients are non-zero and we may scale
                s.add(p == 1)
                s.add(q != 0)
            else:
                s.add(z3.Or(p != 0, q != 0))
            vec[v] = tuple(z3.simplify(p * w1[i] + q * w2[i])
                           for i in range(3))
        else:
            vec[v] = tuple(z3.Real('f%d_%d' % (v, i)) for i in range(3))
    for a, b in itertools.combinations(range(n), 2):
        c = cross(vec[a], vec[b])
        s.add(z3.Or(c[0] != 0, c[1] != 0, c[2] != 0))
    r = s.check()
    if r == z3.sat:
        m = s.model()
        return 'sat', [[m.eval(c, model_completion=True) for c in vec[v]]
                       for v in range(n)]
    return str(r), None


def induced(n, edges, keep):
    idx = {v: i for i, v in enumerate(keep)}
    return len(keep), [(idx[a], idx[b]) for a, b in edges
                       if a in idx and b in idx]


def minimise(n, edges, timeout=5):
    """ Greedily removes vertices, then edges, keeping the graph provably
        unembeddable. """
    keep = list(range(n))
    for v in range(n):
        trial = [w for w in keep if w != v]
        if check(*induced(n, edges, trial), timeout)[0] == 'unsat':
            keep = trial
    n, edges = induced(n, edges, keep)
    for e in list(edges):
        trial = [f for f in edges if f != e]
        if check(n, trial, timeout)[0] == 'unsat':
            edges = trial
    return n, edges


def _worker(q, n, edges, timeout):
    r, vecs = embeddable(n, edges, timeout)
    q.put((r, str(vecs)))


def check(n, edges, timeout):
    """ embeddable() in a child process, with a hard time limit. """
    q = multiprocessing.Queue()
    p = multiprocessing.Process(target=_worker, args=(q, n, edges, timeout))
    p.start()
    p.join(timeout + 2)
    if p.is_alive():
        p.kill()
        p.join()
        return 'unknown', None
    return q.get()


def subgraphs(n, edges):
    """ Subgraphs likely to contain a small obstruction. """
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    def ball(S, r):
        S = set(S)
        for _ in range(r):
            S |= set(w for v in S for w in adj[v])
        return tuple(sorted(S))
    keeps = [ball([v], 2) for v in range(n)]
    keeps += [ball(e, 2) for e in edges]
    keeps += [ball([v], 3) for v in range(n)]
    keeps += [tuple(w for w in range(n) if w != v) for v in range(n)]
    seen = set()
    for k in keeps:
        if k not in seen and len(k) < n:
            seen.add(k)
            yield induced(n, edges, k)


def decide(line, timeout=20, do_min=False):
    n, edges = parse(line)
    r, vecs = check(n, edges, timeout)
    if r == 'sat':
        return 'EMB %s | %s' % (line.strip(), vecs)
    if r != 'unsat':
        for n2, edges2 in subgraphs(n, edges):
            if check(n2, edges2, timeout)[0] == 'unsat':
                n, edges, r = n2, edges2, 'unsat'
                break
    if r != 'unsat':
        return 'UNKNOWN ' + line.strip()
    if do_min:
        n, edges = minimise(n, edges)
    return 'UNEMB %s | %s' % (line.strip(), fmt(n, edges))


def _decide(args):
    return decide(*args)


def main():
    multiprocessing.set_start_method('fork')
    do_min = '-m' in sys.argv
    timeout, jobs = 20, 1
    if '-t' in sys.argv:
        timeout = int(sys.argv[sys.argv.index('-t') + 1])
    if '-j' in sys.argv:
        jobs = int(sys.argv[sys.argv.index('-j') + 1])
    lines = [(l, timeout, do_min) for l in sys.stdin if l.strip()]
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(jobs) as ex:
        for res in ex.map(_decide, lines):
            print(res)
            sys.stdout.flush()


if __name__ == '__main__':
    main()
