"""An extra pole across overlapping pairs, as in 049zzb."""
from collections import Counter
from itertools import combinations as choose, product
from pathlib import Path
import subprocess
import tempfile

from yu_generated import here
from yu_binary import y, Z

dot, cross = y.dot, y.perp
D = {cross(u, v) for u, v in choose(Z, 2)} - set(Z)
roots = sorted(v for v in D if v == tuple(sorted(map(abs, v))))
assert len(D) == 72 and len(roots) == 4


def graphs(counts):
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/"graphs"
        subprocess.run(["g++", "-std=c++20", "-O2", "-DKS_INTERIORS=8",
                        here.parent/"interior/generate.cpp", "-o", exe], check=True)
        words = subprocess.check_output([exe]).splitlines()
    for s in words:
        n = s[0]-63
        assert 1 <= n <= 8
        if n < 5:
            continue
        vs = set(range(n))
        G = [set() for _ in vs]
        E = set()
        for r, (i, j) in enumerate((i,j) for j in range(n) for i in range(j)):
            if (s[1+r//6]-63) & (1 << (5-r%6)):
                G[i].add(j)
                G[j].add(i)
                E.add((i,j))
        if min(map(len,G)) < 2:
            continue
        reach = {0}
        for _ in vs:
            reach = reach.union(*(G[i] for i in reach))
        if reach == vs:
            counts[n, "graphs"] += 1
            yield vs, G, E


def minimal(vs, G, E):
    # Clauses for missing at least one pair in every independent set.
    eligible = {e for e in E if not G[e[0]] & G[e[1]]}
    clauses = []
    for mask in range(1 << len(vs)):
        solution = {i for i in vs if mask >> i & 1}
        if (all(not (G[i] & solution) for i in solution)
                and all(G[i] & solution for i in vs-solution)):
            clauses.append({e for e in eligible if not set(e) & solution})

    def rec(used, denied):
        remaining = [row-denied for row in clauses if not row & used]
        if not remaining:
            if all(any(row & used == {e} for row in clauses) for e in used):
                M = [set() for i in vs]
                for i,j in used:
                    M[i].add(j)
                    M[j].add(i)
                if all(M):
                    assert max(map(len, M)) <= 2
                    yield M, sorted(used)
            return
        for e in sorted(min(remaining, key=len)):
            yield from rec(used|{e}, denied)
            denied = denied|{e}

    yield from rec(set(), set())


def single(vs, G, M, x, counts):
    # x is used only on the exceptional edge, its mate has
    # at least one ordinary pair. Place everything except x.
    rest = vs-{x}
    N = [u & rest for u in M]
    b = max(sorted(rest), key=lambda i: len(N[i]))
    assert len(N[b]) >= 2

    def extend(known):
        counts[len(vs), "nodes"] += 1
        assert len(known) < len(rest)
        def score(j):
            return len(G[j] & known.keys()), len(N[j] & known.keys()), len(N[j])
        i = max(sorted(rest-known.keys()), key=score)
        near = G[i] & known.keys()
        assert near
        if len(near) >= 2:
            a, b = sorted(near)[:2]
            points = [cross(known[a], known[b])]
        else:
            a = known[next(iter(near))]
            points = [cross(a, h) for h in Z if not near & N[i] or not dot(a,h)]
        for v in points:
            if v in Z or v in known.values():
                continue
            if any(bool(dot(v,w)) == (j in G[i]) for j,w in known.items()):
                continue
            if any(cross(v,known[j]) not in Z for j in N[i] & known.keys()):
                continue
            if len(N[i]) > 1 and v not in D:
                continue
            extend({**known, i: v})

    for z in roots:
        extend({b: z})


def double(vs, G, M, first, second):
    # The four other vertices form a prescribed path. Read its
    # order from one degree-one endpoint. The two exceptional
    # edges cross to the non-adjacent pairs on that path.
    rest = vs-set(first)-set(second)
    assert len(rest) == 4
    contacts = []
    for edge in (first, second):
        u,v = edge
        assert M[u] == {v} and M[v] == {u}
        assert len(G[u]) == len(G[v]) == 2
        contacts.append((G[u] | G[v]) & rest)
    assert all(G[i] & rest == M[i] for i in rest)
    c = min(i for i in rest if len(M[i]) == 1)
    a = next(iter(M[c]))
    assert len(M[a]) == 2
    b = next(iter(M[a]-{c}))
    d = next(iter(rest-{c,a,b}))
    assert M[b] == {a,d} and M[d] == {b}
    assert {c,b} in contacts and {a,d} in contacts


def paths():
    # c,a,b,d denotes the prescribed path with internal
    # vertices in D. Return representatives with ordered a,b.
    for a,b in product(D, repeat=2):
        if dot(a,b) or cross(a,b) not in Z:
            continue
        for p,q in product(Z, repeat=2):
            if dot(p,a) or dot(q,b):
                continue
            c,d = cross(p,a),cross(q,b)
            if set((c,d)) & set(Z) or len({a,b,c,d}) < 4:
                continue
            if dot(c,b) and dot(c,d) and dot(a,d):
                yield a,b,c,d


def main():
    counts = Counter()
    for vs,G,E in graphs(counts):
        n = len(vs)
        for M, edges in minimal(vs, G, E):
            counts[n, "lists"] += 1
            for x in vs:
                if len(M[x]) == 1 and len(M[next(iter(M[x]))]) > 1:
                    counts[n, "single"] += 1
                    single(vs, G, M, x, counts)
            for e,f in choose(edges, 2):
                if set(e) & set(f):
                    continue
                if any(j in G[i] or G[i] & G[j] for i,j in product(e,f)):
                    continue
                counts[n, "double"] += 1
                double(vs,G,M,e,f)
    for n in range(5,9):
        print(n, *(counts[n,k] for k in ("graphs", "lists", "single", "nodes", "double")))
    total = 0
    for a,b,c,d in paths():
        h = cross(a,b)
        assert dot(a,a) == dot(b,b) == 5 and dot(h,h) == 1
        assert abs(dot(c,h)) == abs(dot(c,b)) == 5
        assert abs(dot(d,h)) == abs(dot(d,a)) == 5
        for sign in (-1, 1):
            t = tuple(x+sign*y for x,y in zip(a,b))
            assert all(dot(p,h) or dot(p,t) for p in Z)
        total += 1
    print("ordered paths", total)
    assert total == 48


if __name__ == "__main__":
    main()
