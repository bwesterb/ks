"""090f. Nine bases, five marks and at most sixteen available rays."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'fields'))
from critical_fifteen import graph, Y, check as cubic

import nine_example as exact


def members(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def enlarge(D, h):
    """Add h vertices to one of the rigid obstructions through fifteen."""
    n = len(D)
    pairs = [(i, j) for i, j in combinations(range(n), 2) if not D[i] & D[j]]
    options = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in pairs]
    outer = list(combinations(range(n, n+h), 2))
    for nn in combinations_with_replacement(options, h):
        G = list(D) + list(nn)
        for v, S in enumerate(nn, n):
            for i in members(S):
                G[i] |= 1 << v
        for sel in range(1 << len(outer)):
            A = G.copy()
            for e in members(sel):
                i, j = outer[e]
                A[i] |= 1 << j
                A[j] |= 1 << i
            if all((a & b).bit_count() < 2 for a, b in combinations(A, 2)):
                yield A


def forced(A):
    """Recover every determined ray from Yu–Oh. Reject any discrepancy."""
    def cross(u, v):
        return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))

    V = dict(enumerate(Y))
    while len(V) < len(A):
        for i, E in enumerate(A):
            if i in V:
                continue
            near = sorted(set(members(E)) & V.keys())
            if len(near) < 2:
                continue
            v = cross(V[near[0]], V[near[1]])
            for j, w in V.items():
                perp = sum(a*b for a, b in zip(v, w)) == 0
                if not any(cross(v, w)) or perp != bool(E >> j & 1):
                    return False
            V[i] = v
            break
        else:
            break
    return True


def wins(A, W, X, goal):
    if goal <= 0:
        return True
    while X:
        i = (X & -X).bit_length()-1
        X &= X-1
        if wins(A, W, X & ~A[i], goal-W[i]):
            return True
    return False


def explore(A):
    """Try every possible set of pairs and multiset of singletons."""
    n = len(A)
    pairs, bases = [], []
    T = [0]*n
    for i in range(n):
        for j in members(A[i] & ((1 << i)-1)):
            if A[i] & A[j]:
                k = (A[i] & A[j]).bit_length()-1
                if k < j:
                    bases.append((k, j, i))
                    for v in (k, j, i):
                        T[v] += 1
            else:
                pairs.append((i, j))
    b = len(bases)
    if b not in (4, 5, 6):
        return
    p, s = 13-2*b, b-4
    uncovered = {j for j in range(n) if not T[j]}
    if len(uncovered) > 2*p+s:
        return
    for P in combinations(pairs, p):
        missing = uncovered - {x for e in P for x in e}
        if len(missing) > s:
            continue
        L = T.copy()
        for i, j in P:
            L[i] += 1
            L[j] += 1
        if wins(A, L, (1 << n)-1, 8):
            continue
        for S in combinations_with_replacement(range(n), s):
            if missing - set(S):
                continue
            W = L.copy()
            for i in S:
                W[i] += 1
            assert min(W) > 0 and sum(W) == 22
            if not wins(A, W, (1 << n)-1, 8):
                assert wins(A, W, (1 << n)-1, 7)
                yield P, S, W


def cases():
    for D in (graph(Y), cubic()):
        for h in range(17-len(D)):
            yield f'{len(D)}+{h}', enlarge(D, h)
    path = ROOT/'fields/critical_sixteen.txt'
    yield '16', (list(map(int, row.split()[1:])) for row in path.read_text().splitlines())

def verify_completion(V, metric, P, A):
    """Check all dots and all triples after adding the three pair normals."""
    from nine_example import cross, product, add, Z
    assert len(V) == 16 and len(P) == 3
    for i, j in P:
        V.append(cross(product(metric, V[i]), product(metric, V[j])))
    G = [0]*19
    for i, j in combinations(range(19), 2):
        assert cross(V[i], V[j]) != (Z, Z, Z)
        a, b, c = product(product(metric, V[i]), V[j])
        if add(a, add(b, c)) == Z:
            G[i] |= 1 << j
            G[j] |= 1 << i
    assert all(G[i] % (1 << 16) == a for i, a in enumerate(A))
    for k, (i, j) in enumerate(P, 16):
        assert G[i] & G[j] == 1 << k
        assert [tuple(sorted((x, y))) for x, y in combinations(members(G[k]), 2)
                if G[x] >> y & 1] == [tuple(sorted((i, j)))]


def check_rows(index, P, A):
    vec = exact.vector
    if index == 3:
        V = [(-1, 0, 2), (1, 0, 0), (-1, -2, -2), (1, -1, 0),
             (1, -1, 2), (1, 0, 1), (2, 1, 1), (0, 1, 1),
             (2, -2, 1), (0, 0, 1), (-2, 0, 1), (-1, -1, 1),
             (0, -1, 1), (-1, -1, 0), (0, 1, 0), (1, -1, -1)]
        verify_completion([vec(*v) for v in V], vec(1, 1, 1), P, A)
    else:
        assert index == 6
        order = (2, 8, 4, 9, 1, 7, 14, 11, 6, 10, 0, 5, 13, 3, 12, 15)
        U = exact.rays()
        verify_completion([U[order.index(i)] for i in range(16)], exact.metric, P, A)


def check_extra(A, P, S, W):
    F = (1 << 13)-1
    bodies = {i for i, v in enumerate(Y) if all(v)}
    extra = {13, 14, 15}
    assert all(set(members(A[i])) >= extra-{i} for i in extra)
    assert len(P) == 3 and len(S) == 1
    assert {i for i, j in P} == extra and {j for i, j in P} == bodies-set(S)
    assert S[0] in bodies and all(A[i] & F == 1 << j for i, j in P)
    assert all(w == 1 + (i in extra or sum(map(abs, Y[i])) == 1)
               for i, w in enumerate(W))
    # Place the extra triple by 073d. Its t there is t−1 with
    # t = (sqrt(5)−1)/2 in the arithmetic of nine_example.
    v = [(-1, 1), (0, 1)]
    V = [exact.vector(*u) for u in Y]
    first = exact.vector(1, *v)
    triple = [first[k:]+first[:k] for k in range(3)]
    def dot(u, w):
        a, b, c = exact.product(u, w)
        return exact.add(a, exact.add(b, c))

    # Coordinate permutations and sign changes give S4 on the bodies.
    from itertools import permutations, product
    for p in permutations(range(3)):
        for signs in product((1, -1), repeat=2):
            q = [tuple((a*d, b*d) for (a, b), d in zip(
                [u[j] for j in p], (1,)+signs)) for u in triple]
            if all(dot(q[i-13], V[j]) == exact.Z for i, j in P):
                verify_completion(V+q, exact.vector(1, 1, 1), P, A)
                return
    raise AssertionError


def main():
    for name, data in cases():
        graphs = good = 0
        count = Counter()
        for i, A in enumerate(data):
            graphs += 1
            if name.startswith('13+') and not forced(A):
                continue
            good += 1
            for P, S, W in explore(A):
                if name == '13+3':
                    check_extra(A, P, S, W)
                    count['extra'] += 1
                else:
                    assert name == '16' and i in (3, 6)
                    check_rows(i, P, A)
                    high = {j for j, w in enumerate(W) if w == 2}
                    assert max(W) == 2
                    assert high == ({1, 9, 12, 13, 14, 15} if i == 3
                                    else {0, 6, 12, 13, 14, 15})
                    count[i] += 1
        print(name, graphs, good, dict(count), flush=True)


if __name__ == '__main__':
    main()
