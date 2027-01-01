"""Check the six-basis bound of 088i. Use Python 3.10+ and a C++20 compiler."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import os
import subprocess
import tempfile

import five_cap as cap
from five_patterns import automorphisms, contexts, edges, relabel, vertices
import check

assert __debug__
HERE = Path(__file__).resolve().parent
D = F(361, 5000)


def example():
    # A rational arrangement within 0.000264 of the lower bound.
    x, y, z, t = F(1943, 2879), F(1086, 1307), F(1771, 1480), F(293, 143)
    i, j, k = F(272, 1471), F(1441, 2498), F(298, 1401)
    pole = (1, F(3071, 2954), F(1164, 2887))

    def cross(a, b):
        return tuple(a[n-2]*b[n-1]-a[n-1]*b[n-2] for n in range(3))

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def height(a):
        return F(dot(a, pole)**2, dot(a, a)*dot(pole, pole))

    v = [(1, 0, 0), (0, 1, 0), (0, x, 1), (1, i, -i*x), (y, 0, 1),
         None, (0, z, 1), (1, j, -j*z), (t, 0, 1), None, None, (k, 1, -k*t)]
    v[5], v[9], v[10] = cross(v[2], v[4]), cross(v[3], v[8]), cross(v[7], v[11])
    pairs = [(r, r+1) for r in range(0, 12, 2)]
    v += [cross(v[a], v[b]) for a, b in pairs]
    assert all(any(cross(a, b)) for a, b in combinations(v, 2))
    E = {(a, b) for a, b in combinations(range(18), 2) if dot(v[a], v[b]) == 0}
    bases = [s for s in combinations(range(18), 3) if set(combinations(s, 2)) <= E]
    assert bases == [(a, b, 12+r) for r, (a, b) in enumerate(pairs)]
    assert all(E.intersection(combinations(sel, 2)) for sel in product(*pairs))
    bound = max(map(height, v[12:]))
    assert D < bound < F(724632, 10**7) < min(map(height, v[:12]))
    print('example', bound, float(bound))


def preliminary():
    # A shift of the pole takes care of a forced choice.
    a, b = F(890968, 10**6), F(1414214, 10**6)
    assert a*a < (1-D)*(1-2*D) and b*b > 2
    assert 5*(1+a-D*b)**2 > 16

    angular(D)


def angular(bound):
    # 027e section 3, at most three pairs.
    check.check_pi()
    path = check.HERE / 'margin7.txt'
    L, B, C, P = check.check(path)
    N, profiles, Q = check.certificate(path)
    U = [sum(w[i] for e, p, w in profiles) for i in range(N+1)]
    lows = [min(U[i]+U[k-i]-Q[i,k-i] for i in range(k+1))
            for k in range(N, -1, -1)]
    assert B == lows[0]
    x = N*bound
    i, t = int(x), x-int(x)
    A = min([L, *lows[:i+1], (1-t)*lows[i]+t*lows[i+1]])
    assert 3*A+3*L > 5*P+15*C
    print('angular surplus', 3*A+3*L-5*P-15*C)


def incidence(H):
    """Sort contexts by signature and minimise the list of vertex memberships."""
    I = [[j for j, g in enumerate(H) if i in g] for i in range(vertices(H))]
    f = [tuple(sorted(len(I[j]) for j in g)) for g in H]
    parts = [tuple(i for i, t in enumerate(f) if t == w) for w in sorted(set(f))]
    ans = []
    for rows in product(*(permutations(part) for part in parts)):
        perm = sum(rows, ())
        T = {p: i for i, p in enumerate(perm)}
        ans.append(tuple(sorted(sum(1 << T[j] for j in a) for a in I)))
    return min(ans)


def distant(H, x, y):
    reach = {x}
    for _ in range(3):
        reach.update(set().union(*(e for e in H if reach.intersection(e))))
    return y not in reach


def systems(pairs):
    seen = set()
    for H in contexts(5):
        n = vertices(H)
        k = sum(len(a) == 2 for a in H)
        if k not in [pairs-1, pairs]:
            continue
        length = 2 if k == pairs-1 else 3
        for same in range(length+1):
            for t in combinations(range(n), same):
                if not all(distant(H, x, y) for x, y in combinations(t, 2)):
                    continue
                G = H + (t+tuple(range(n, n+length-same)),)
                code = incidence(G)
                if code not in seen:
                    seen.add(code)
                    yield G


def stars(H):
    if vertices(H) != sum(map(len, H)):
        yield ()
        return
    # In disjoint contexts each slot needs a contact to a different context.
    G = sorted(H, key=lambda e: -len(e))
    u = G[0]
    triples = [c[0] for c in G[1:] if len(c) == 3]
    pairs = [c[0] for c in G[1:] if len(c) == 2]
    for full in range(len(u)+1):
        if full <= len(triples) and len(u)-full <= len(pairs):
            yield tuple(zip(u, triples[:full] + pairs[:len(u)-full]))


def data(groups):
    for H in groups:
        S = list(stars(H))
        masks = [sum(1 << j for j in c) for c in H]
        row = [vertices(H), *masks, len(S)]
        for s in S:
            row.extend([len(s), *(j for e in s for j in e)])
        yield ' '.join(map(str, row)) + '\n'


def generate(binary, groups):
    proc = subprocess.run([binary], check=True, input=''.join(data(groups)),
                          stdout=subprocess.PIPE, text=True)
    stream = iter(proc.stdout.splitlines())
    for H in groups:
        cases = set()
        for v in stream:
            k, *e = map(int, v.split())
            if k == -1:
                break
            assert 2*k == len(e)
            cases.add(tuple(sorted(zip(e[::2], e[1::2]))))
        else:
            raise ValueError('missing rows')
        if not cases:
            continue
        aut = list(automorphisms(H))
        while cases:
            extra = min(cases)
            for p in aut:
                cases.discard(relabel(extra, p))
            yield H, extra
    assert next(stream, None) is None


def examine(H, extra, lines, count, bound=D):
    pole, v = cap.eliminate(H)
    low = [cap.minus(pole, v[a], v[b]) for a, b in (g for g in H if len(g) == 2)]
    graph = edges(H) + list(extra)
    zeros = [(y, cap.minus(y, pole)) for y in v] + [(v[a], v[b]) for a, b in graph]

    def visit(inequalities, ordered=()):
        op, *row = next(lines).split()
        count[op] += 1
        args = tuple(map(int, row))
        if op == 'L':
            cap.check_form(args, pole, low, zeros, inequalities, bound)
            return
        if op == 'W':
            x, *three = args
            assert len(three) == len(set(three)) == 3
            assert all(tuple(sorted([x, i])) in graph for i in three)
            for i, j in combinations(three, 2):
                for z, y in [(i, j), (j, i)]:
                    A = [(1, v[z], cap.minus(v[y], v[z]))]
                    visit(inequalities+[A], ordered+((x, y, z),))
            return

        assert op == 'S' and args in ordered
        # The same-side branch distinguished y (larger) and z (smaller).
        x, y, z = args
        X, Y, Z = v[x], v[y], v[z]
        assert F(3, 17)**2 <= F(4, 5)*F(1, 25)
        assert F(21, 79)**2 <= F(4, 5)*F(9, 100)

        def form(r, s, t, u):
            # r h + s B + t L + u M
            return [(r, pole, pole), (-r, X, X), (s, Y, Y), (t, Z, Z), (u, Y, Z)]

        visit(inequalities + [form(0, 4, -5, 0)], ordered)
        visit(inequalities + [form(-24, 25, -1, 0)], ordered)
        visit(inequalities + [form(0, -3, -17, 20), form(-91, 100, -9, 0)], ordered)
        visit(inequalities + [form(0, -21, -79, 100)], ordered)

    visit([])


def run(binary):
    lines = iter((HERE / 'six_cap.txt').read_text().splitlines())
    for pairs, n, expected in [(6, 37, 68), (5, 120, 338), (4, 253, 463)]:
        groups = list(systems(pairs))
        assert len(groups) == n
        count = Counter()
        for j, (H, extra) in enumerate(generate(binary, groups)):
            assert next(lines) == f'P {pairs} {j}'
            examine(H, extra, lines, count)
        assert j+1 == expected
        print(pairs, n, j+1, dict(count), flush=True)
    assert next(lines, None) is None


if __name__ == '__main__':
    preliminary()
    example()
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / 'six_patterns'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        HERE / 'six_patterns.cpp', '-o', binary], check=True)
        run(binary)
