"""090e. Integer arithmetic in Q[t]/(t^2+t-1) for the 29-ray example."""
from collections import Counter
from itertools import combinations


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def mul(a, b):
    r, s = a
    u, v = b
    return r*u+s*v, r*v+s*u-s*v


def product(a, b):
    return tuple(mul(x, y) for x, y in zip(a, b))


def vector(*args):
    return tuple((v, 0) if isinstance(v, int) else v for v in args)


Z = (0, 0)
t, u, h, v = (0, 1), (0, -1), (1, 1), (2, 1)
metric = vector(t, v, 1)


def cross(a, b):
    return tuple(sub(mul(a[i-2], b[i-1]), mul(a[i-1], b[i-2])) for i in range(3))


def orth(a, b):
    return cross(product(metric, a), product(metric, b))


def dot(a, b):
    r, s, q = product(product(metric, a), b)
    return add(add(r, s), q)


def rays():
    V = [
        vector(v, -1, v), vector(0, 1, 1), vector(1, t, u), vector(0, 1, v),
        vector(v, -1, (-1, -1)), vector(0, u, 1), vector(1, 0, 0),
        vector(1, 0, 1), vector(0, 1, 0), vector(1, t, 0), vector(0, 0, 1),
        vector(1, -1, 1), vector(-1, 0, t), vector(-1, u, h),
        vector((-2, -1), 1, 0), vector(-1, u, -1)
    ]
    V.extend(orth(V[i], V[i+1]) for i in (0, 2, 4))
    a = orth(V[16], V[18])
    p = orth(V[6], a)
    q = orth(V[6], p)
    b = orth(q, V[17])
    V.extend([p, q, a, b, orth(a, V[16]), orth(b, V[17])])
    x, y = orth(a, vector(1, 2, 3)), orth(b, vector(3, 2, 1))
    V.extend([x, orth(a, x), y, orth(b, y)])
    return V


def check():
    V = rays()
    assert len(V) == 29
    A = [set() for v in V]
    for i, j in combinations(range(29), 2):
        assert cross(V[i], V[j]) != (Z, Z, Z)
        if dot(V[i], V[j]) == Z:
            A[i].add(j)
            A[j].add(i)
    B = [(i, j, k) for i, j, k in combinations(range(29), 3)
         if j in A[i] and k in A[i] & A[j]]
    rest = [(0, 1, 16), (2, 3, 17), (4, 5, 18), (6, 8, 10), (6, 19, 20),
            (7, 8, 12), (9, 10, 14), (11, 12, 15), (13, 14, 15)]
    hit = [(16, 21, 23), (17, 22, 24), (21, 25, 26), (22, 27, 28)]
    assert B == sorted(rest+hit)
    r = Counter(i for b in B for i in b)
    assert Counter(r.values()) == {1: 19, 2: 10}
    extra = {(i, j) for i in range(29) for j in A[i] if j > i and not A[i] & A[j]}
    assert extra == {(0, 9), (0, 12), (1, 6), (1, 13), (2, 7), (2, 14),
                     (3, 6), (3, 11), (4, 7), (4, 9), (5, 6), (5, 15),
                     (18, 21), (19, 21), (20, 22)}
    assert all(min(r[i], r[j]) == 1 for i, j in extra)
    assert 21 not in A[22]
    have = set(range(21)) - A[21] - A[22]
    assert have == set(range(16))
    take = {16, 17, 4, 6, 25, 27, 12, 14}
    assert all(take.intersection(b) for b in B) and all(not (take & A[i]) for i in take)
    count = Counter()
    for bits in range(1 << 16):
        S = {i for i in have if bits >> i & 1}
        if all(not (S & A[i]) for i in S):
            count[sum(bool(S.intersection(b)) for b in rest)] += 1
    assert max(count) == 7 and count[7] == 45
    print("rays", len(V), "bases", len(B), "extra pairs", len(extra))
    print("independent sets by number hit", sorted(count.items()))


if __name__ == '__main__':
    check()
