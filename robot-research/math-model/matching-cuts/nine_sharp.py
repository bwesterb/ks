"""090h. Exact arithmetic in Z[s] with s^2=2 and metric diag(2,s,2)."""
from collections import Counter
from itertools import combinations

# The tuple (a,b) denotes a+bs. Integers are allowed on input.
s = (0, 1)
O = (0, 0)
coords = [
    (s, (2,-1), 0), ((-2,-1), 2, (2,1)), ((-2,1), 2, (0,-1)),
    (s, (2,1), 0), (s, (-2,-2), (0,-1)), (2, (-4,-1), 0),
    ((-1,-2), -2, (3,3)), ((6,5), (4,2), (4,3)), (1,-1,0),
    (s, 2, (-2,-1)), (s, 2, s), (s, 2, (0,-1)),
    ((2,1), -2, s), (0,1,1), (1,0,0), (0,0,1), (-1,0,1),
    (1,0,1), (0,1,0)
]


def pair(q):
    return (q, 0) if isinstance(q, int) else q


def mul(x, y):
    (a,b), (c,d) = x, y
    return a*c+2*b*d, a*d+b*c


def diff(x, y):
    return x[0]-y[0], x[1]-y[1]


def normal(a, b):
    cross = [diff(mul(a[i], b[j]), mul(a[j], b[i]))
             for i, j in [(1,2), (2,0), (0,1)]]
    cross[1] = mul(s, cross[1])
    return tuple(cross)


def perpendicular(a, b):
    terms = [mul(w, mul(x, y)) for w, x, y in zip([(2,0), s, (2,0)], a, b)]
    return tuple(map(sum, zip(*terms))) == O


def build():
    p = [tuple(map(pair, row)) for row in coords]
    # The two choices are built before their extra contacts are completed.
    for i, j, k in [(19,1,2), (20,3,15), (21,4,17), (24,20,21),
                    (22,0,24), (23,0,22), (25,19,23), (26,20,24),
                    (27,21,24), (28,19,25), (29,23,25)]:
        while len(p) <= i:
            p.append(None)
        assert p[i] is None
        p[i] = normal(p[j], p[k])
    assert len(p) == 30 and all(any(v != O for v in x) for x in p)
    assert all(normal(x, y) != (O, O, O) for x, y in combinations(p, 2))
    return [{j for j, y in enumerate(p) if perpendicular(x, y)} for x in p]


bases = [(0,22,23), (1,2,19), (3,15,20), (4,17,21), (5,6,7),
         (8,9,10), (11,12,13), (14,15,18), (16,17,18),
         (20,24,26), (21,24,27), (19,25,28), (23,25,29)]


def check():
    adj = build()
    actual = [(i,j,k) for i,j,k in combinations(range(30), 3)
              if j in adj[i] and k in adj[i] & adj[j]]
    assert sorted(bases) == actual
    extra = [(i,j) for i,j in combinations(range(30), 2)
             if j in adj[i] and not adj[i] & adj[j]]
    assert extra == [(0,2), (0,4), (0,15), (1,3), (1,17), (2,10),
                     (2,13), (3,12), (4,9), (5,15), (6,12), (7,9),
                     (8,11), (8,15), (10,16), (11,17), (13,14), (22,24)]
    mult = Counter(i for b in bases for i in b)
    assert len(mult) == 30 and Counter(mult.values()) == {1:21, 2:9}
    assert max(sum(mult[i] == 2 for i in b) for b in bases) == 2
    for i, b in enumerate(adj):
        for j in b:
            if mult[i] == mult[j] == 2:
                assert adj[i] & adj[j]
    assert adj[24] == {20,21,22,26,27} and adj[25] == {19,23,28,29}
    assert 25 not in adj[24]
    live = [set(b) - adj[24] - adj[25] for b in bases[:9]]
    assert [len(b) for b in live] == [1,2,2,2,3,3,3,3,3]
    assert set.union(*live) == set(range(19))

    def hits(S):
        assert all(not (adj[i] & S) for i in S)
        return sum(not S.isdisjoint(b) for b in bases)

    assert hits({0,1,5,8,12,14,16,20,21,25}) == 13
    assert hits({7,10,13,15,17,24,25}) == 11
    counts = Counter()

    def visit(i, S):
        if i == 19:
            weight = sum(bool(b & S) for b in live)
            assert weight == sum(mult[x] for x in S)
            counts[weight] += 1
            return
        visit(i+1, S)
        if not adj[i] & S:
            visit(i+1, S | {i})

    visit(0, set())
    assert max(counts) == 7
    print(len(bases), sum(map(len, adj))//2, sorted(counts.items()))


if __name__ == '__main__':
    check()
