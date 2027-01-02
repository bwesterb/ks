"""109f. Search for failures of a single open cap in the height-four box."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
import subprocess
import sys

from majority import Family, mask, minimal, step
from positions import integers, forbidden, witness


def box(h):
    return [v for v in product(range(-h, h+1), repeat=3)
            if v > (0, 0, 0) and gcd(*v) == 1]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def system(h):
    V = box(h)
    A = [{j for j, v in enumerate(V) if not dot(u, v)} for u in V]
    B = sorted((i, j, k) for i, a in enumerate(A)
               for j in a if i < j for k in a & A[j] if j < k)
    W = sorted({i for b in B for i in b})
    m = {i: j for j, i in enumerate(W)}
    return [V[i] for i in W], [tuple(m[i] for i in b) for b in B]


def clauses(U, B, k):
    occ = [mask(j for j, b in enumerate(B) if i in b) for i in range(len(U))]
    heights = [dot(u, u) for u in U]
    D = set()
    for p in box(k):
        a, d = (1 << len(B))-1, dot(p, p)
        for u, e, b in zip(U, heights, occ):
            if 2*dot(u, p)**2 > d*e:
                a &= ~b
        D.add(a)
    M = sorted(minimal(D), key=lambda x: (x.bit_count(), x))
    print("sample poles, distinct clauses, minimal", len(box(k)), len(D), len(M))
    return M


def run(program, U, B, M):
    rows = [' '.join(map(str, (len(U), len(B), len(M))))]
    rows += [' '.join(map(str, b)) for b in B]
    rows += [' '.join(map(str, [m.bit_count()] +
                          [i for i in range(len(B)) if m >> i & 1])) for m in M]
    out = subprocess.run([program], input='\n'.join(rows)+'\n',
                         text=True, capture_output=True, check=True)
    print(out.stderr.strip())
    leaves = {tuple(sorted(U[i] for i in map(int, line.split())))
              for line in out.stdout.splitlines()}
    print("distinct leaves by size", sorted(Counter(map(len, leaves)).items()))
    return leaves


def normal(v):
    return v if v > (0, 0, 0) else tuple(-x for x in v)


def orbit(X):
    return {tuple(sorted(normal(tuple(v[i]*s for i, s in zip(p, h))) for v in X))
            for p in permutations(range(3)) for h in product([-1, 1], repeat=3)}


def cores(U, B, M):
    index = {x: j for j, x in enumerate(U)}

    def find(X):
        S = {index[x] for x in X}
        present = mask(j for j, b in enumerate(B) if S.issuperset(b))
        misses = {a & present for a in M}
        # In these small cases the forced singleton clauses suffice.
        fixed = {i for i in range(len(B)) if (1 << i) in misses}
        goal = mask(fixed)
        assert all(m & goal for m in misses)
        return {frozenset(U[i] for i in B[j]) for j in fixed}
    return find


def audit_ck(U, B, ck, find):
    goal = find(ck)
    assert len(goal) == 17
    f = Family.integers(ck)
    assert len(f.B) == 17 and not list(f.choices(f.B))
    # Every active added ray lies in some new basis. With at most
    # two added rays, use a pair from one basis or two singleton additions.
    old = set(ck)
    add = {frozenset(U[i] for i in b) - old for b in B}
    add = {d for d in add if len(d) <= 2}
    single = [d for d in add if len(d) == 1]
    add.update(a | b for a, b in combinations(single, 2))
    print("CK extensions, including original", len(add))
    for d in add:
        assert find(old | d) == goal


def describe(X, fixed):
    f = Family.integers(X)
    J = [b for b in f.B if frozenset(X[i] for i in b) in fixed]
    assert len(J) == len(fixed) and set().union(*J) == f.X
    choices = list(f.choices(J))
    assert set(choices) == set(f.choices(f.B))
    height = max(max(map(abs, v)) for v in X)
    pairs = sum(map(len, f.A))//2
    print(len(orbit(X)), height, pairs, len(f.B), len(J), len(choices), end=' ')
    if not choices:
        print("KS")
        return "KS"
    # If any selection passes the preliminary test, supply its
    # positive integer certificate. Otherwise all have bad triples.
    for S in choices:
        if not any(forbidden(f, *t) for t in combinations(sorted(S), 3)):
            witness(f, mask(S))
            print("cap")
            return "cap"
    if len(choices) == 12:
        assert set(X) == {v for v in box(2) if tuple(sorted(map(abs, v))) in {
            (0, 0, 1), (0, 1, 1), (0, 1, 2), (1, 2, 2)}}
        assert len(J) == 13 and all(any(sum(map(abs, X[i])) > 1 for i in b) for b in J)
        print("three rounds (109e)")
        return "three"
    poles = f.poles(10)
    assert any(0 in step(minimal(mask(S) & ~p for p in poles)) for S in choices)
    print("one round")
    return "one"


def main(program, verbose):
    U, B = system(4)
    print("rays, active, bases", len(box(4)), len(U), len(B))
    M = clauses(U, B, 12)
    leaves = run(program, U, B, M)
    find = cores(U, B, M)
    ck = tuple(tuple(a for a, _ in v) for v in Family("ck31").V)
    assert all(not b for v in Family("ck31").V for _, b in v)
    copies = orbit(ck)
    assert len(copies) == 6 and copies <= leaves
    audit_ck(U, B, ck, find)
    keep = {X for X in leaves if not any(set(X).issuperset(c) for c in copies)}
    assert all(len(X) == 33 for X in keep)
    print("remaining leaves", len(keep))
    print("copies height pairs all forced choices result")
    results = Counter()
    while keep:
        X = min(keep)
        O = orbit(X)
        assert O <= keep
        keep -= O
        kind = describe(X, find(X))
        results[kind] += len(O)
        if verbose and kind != "cap":
            print(X)
        if kind == "KS":
            if len(O) == 24:
                assert tuple(integers(33)) in O
            else:
                part = {v for v in box(2) if tuple(sorted(map(abs, v))) in {
                    (0, 0, 1), (0, 1, 1), (1, 1, 1), (1, 1, 2)}
                    or (tuple(sorted(map(abs, v))) == (0, 1, 2) and v[2])}
                assert tuple(sorted(part)) in O
    print(results)


if __name__ == "__main__":
    assert __debug__
    main(sys.argv[1], "-v" in sys.argv[2:])
