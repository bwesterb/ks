"""109d. Exact maximal ordinary caps and three-pole feasibility."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd, sqrt
from majority import Family, HERE, SCALE, dot, hitting_sets, mask, minimal, sign, square


def integers(n):
    if n in (20, 21):
        # The two configurations of 095c, identified by number of bases.
        file = HERE.parent/'interior'/f'eleven_side_{2*n-5}.txt'
        return [tuple(map(int, row.split())) for row in file.read_text().splitlines()]
    planes = {x for x in product(range(-2, 3), repeat=3)
              if 0 in x and x > (0, 0, 0) and gcd(*x) == 1}
    if n == 33:
        planes -= {(1, 2, 0), (2, -1, 0)}
    interior = {
        33: [(1,-2,-1),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,1),(1,-1,2),(1,1,-1),
             (1,1,1),(1,1,2),(1,2,-2),(2,-2,-1),(2,1,-1),(2,1,1),(2,1,2)],
        34: [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(2,1,1),(2,1,-1),(2,-1,1),
             (1,2,-1),(1,-2,1),(1,-2,-1),(1,1,2),(1,1,-2),(1,-1,-2)],
        35: [(1,-2,-1),(1,-1,-2),(1,-1,-1),(1,-1,1),(1,-1,2),(1,1,-2),(1,1,-1),
             (1,1,1),(1,2,1),(1,4,-2),(2,-1,-1),(2,-1,1),(2,1,1),(2,1,3)]
    }
    return sorted(planes | set(interior[n]))


def forbidden(f, i, j, k):
    if f.bad(i, j, k):
        return True
    a, b, c = (f.lower(u, v)+1 for u, v in ((i, j), (i, k), (j, k)))
    return a+b+c < SCALE and 4*a*b*c <= SCALE*(SCALE-a-b-c)**2


def witness(f, S):
    # Floating point only proposes a pole. Its integer version must pass
    # every strict comparison using the original vectors in Z[sqrt(2)].
    L = [i for i in sorted(f.X) if S >> i & 1]
    W = [tuple(sign(f.G[i][L[0]])*(a+sqrt(2)*b)/sqrt(f.N[i])
               for a, b in f.V[i]) for i in L]

    def sub(x, y):
        return [a-b for a, b in zip(x, y)]

    def cross(x, y):
        return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]

    def candidates():
        yield from W
        for x, y in combinations(W, 2):
            yield [a+b for a, b in zip(x, y)]
        for x, y, z in combinations(W, 3):
            yield cross(sub(x, y), sub(x, z))

    for p in candidates():
        d = sum(t*t for t in p)
        if d < 1.e-24:
            continue
        if not all(2*sum(a*b for a, b in zip(w, p))**2 > d for w in W):
            continue
        h = tuple(round(t*10**10/sqrt(d)) for t in p)
        e = sum(t*t for t in h)
        for i in L:
            a, b = square(dot([(t, 0) for t in h], f.V[i]))
            if sign((2*a-e*f.N[i], 2*b)) <= 0:
                break
        else:
            return h
    raise AssertionError(('unverified maximal cap candidate', S))


def caps(f):
    links = [[] for _ in f.V]
    for i, j, k in combinations(sorted(f.X), 3):
        if i not in f.A[j] and k not in f.A[i] | f.A[j] and forbidden(f, i, j, k):
            for a, b, c in ((i, j, k), (j, i, k), (k, i, j)):
                links[a].append((b, c))

    def visit(S, left, earlier):
        if not left and not earlier:
            yield mask(S)
        while left:
            x = min(left)
            left.remove(x)
            R = f.A[x] | {b if c in S else c
                          for b, c in links[x] if b in S or c in S}
            yield from visit(S | {x}, left-R, earlier-R)
            earlier.add(x)

    M = list(visit(set(), set(f.X), set()))
    for s in M:
        witness(f, s)
    return M


def audit(f):
    bs = [mask(b) for b in f.B]
    M = caps(f)
    full = (1 << len(bs))-1
    # A colouring must omit some basis of the core. Conversely a triple
    # of caps will witness every omission of one of these bases.
    core = [b for b in f.B if next(f.choices([a for a in f.B if a != b]), None)]
    assert not list(f.choices(core))
    need = {i for i, b in enumerate(f.B) if b in core}
    failures = minimal(mask(i for i, b in enumerate(bs) if not b&s) for s in M)
    obstructions = hitting_sets(sorted(failures, key=int.bit_count))
    no_cap = set()
    for obs in obstructions:
        sub = full ^ obs
        while True:
            no_cap.add(sub | obs)
            if not sub:
                break
            sub = (sub-1) & (full ^ obs)
    extra = len(no_cap) - 2**(len(bs)-len(core))

    all_caps = (1 << len(M))-1
    marks = {1 << x: mask(i for i, m in enumerate(M) if m >> x & 1) for x in f.X}

    def third(a, b):
        if not (a and b):
            return marks[a | b] if a | b else 0
        return all_caps if a == b else marks[a] | marks[b]

    count = forced = possible = 0
    for A, B in combinations_with_replacement(M, 2):
        count += 1
        L = [third(A & b, B & b) for b in bs]
        forced += all(L)
        pref = [all_caps]
        for c in L:
            pref.append(pref[-1] & c)
        assert not pref[-1]
        suffix = all_caps
        for i in reversed(range(len(bs))):
            if pref[i] & suffix:
                need.discard(i)
            suffix &= L[i]
        h = all_caps
        for v, b in zip(L, bs):
            if not (A & b and B & b):
                h &= v
        possible += bool(h)
    assert not need
    print(len(f.X), len(bs), len(core), len(M), count, forced, possible, extra)


def example():
    data = [v for i, v in enumerate(integers(21)) if i not in (6, 9, 14)]
    P = [(1, 1, 4), (1, 2, 3), (1, -7, 3), (1, 0, 2), (2, 1, 3), (3, -2, -1)]

    def majority(A, B, C):
        return (A & B) | (B & C) | (C & A)

    for ext in (False, True):
        X = data + [(5, -1, 2)]*ext
        f = Family.integers(X)
        S, = f.choices(f.B)
        assert len(f.B) == 19 + ext
        assert set().union(*f.B) == f.X
        assert len(S) == 11 + ext
        orig = [i for i in range(37) if i not in (6, 9, 14)] + ([37] if ext else [])
        assert {orig[j] for j in S} == {0, 1, 4, 5, 10, 15, 19, 22, 23, 27, 28} | ({37} if ext else set())
        if ext:
            assert {orig[i] for i in f.A[-1]} == {8, 24}
        else:
            redundant = frozenset(X.index(integers(21)[k]) for k in (17, 24, 27))
            assert redundant in f.B
            reduced = [b for b in f.B if b != redundant]
            assert set().union(*reduced) == f.X
            assert list(f.choices(reduced)) == [S]
        h = len({tuple(sign(f.G[i][j])*sign(f.G[i][min(S)]) for j in sorted(S))
                 for i in sorted(S)})
        assert h == (5 if ext else 3)
        A, B, C, D, E, F = [{i for i, v in enumerate(X)
                               if 2*sum(a*b for a, b in zip(v, p))**2 >
                               sum(a*a for a in v)*sum(b*b for b in p)} for p in P]
        V = majority(A, B, C)
        if ext:
            V = majority(V, majority(A, D, E), majority(B, E, F))
        assert V == S
        print('unique', len(f.X), len(f.B), h, sorted(S))


if __name__ == '__main__':
    for name in ('ck31', 'peres33', 33, 34, 35, 20, 21):
        f = Family(name) if isinstance(name, str) else Family.integers(integers(name))
        audit(f)
    example()
