"""057zzay. Twenty-five distinct real rays force a pair by parity."""
from collections import Counter
from itertools import combinations

B = [(0, 2, 3), (1, 20, 22), (2, 4, 5), (3, 6, 7),
     (4, 8, 9), (5, 10, 11), (6, 12, 13), (7, 14, 15),
     (8, 12, 23), (9, 16, 17), (10, 14, 24), (11, 16, 18),
     (13, 17, 19), (15, 18, 21), (19, 20, 21), (22, 23, 24)]

# Use pairs for elements of Z[sqrt(7)] in the metric diag(6,2,1).
def mul(a, b):
    x, y = a
    z, w = b
    return x*z+7*y*w, x*w+y*z


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def dot(p, q):
    v = [mul(mul(x,y), (k, 0)) for x,y,k in zip(p,q,(6,2,1))]
    return tuple(map(sum, zip(*v)))


def cross(p, q):
    return tuple(mul((k,0), sub(mul(p[i-2],q[i-1]), mul(p[i-1],q[i-2])))
                 for i,k in enumerate((1,3,6)))


def place():
    seeds = {0: (1,0,0), 2: (0,1,0), 3: (0,0,1),
             4: (1,0,(-1,1)), 6: (-1,(2,1),0), 16: (0,1,2)}
    order = [(5,2,4), (7,3,6), (9,4,16), (8,4,9), (11,5,16),
             (10,5,11), (17,9,16), (18,11,16), (12,6,8), (13,6,12),
             (14,7,10), (15,7,14), (23,8,12), (24,10,14), (19,13,17),
             (21,15,18), (20,19,21), (22,23,24), (1,20,22)]
    v = {i: tuple((x,0) if isinstance(x,int) else x for x in ray)
         for i,ray in seeds.items()}
    for t,i,j in order:
        assert t not in v
        v[t] = cross(v[i], v[j])
    assert len(v) == 25
    return v


def check():
    v = place()
    rays = range(25)
    pairs = {p for t in B for p in combinations(t,2)} | {(0,16), (1,16)}
    for i, j in combinations(rays, 2):
        assert any(z != (0,0) for z in cross(v[i], v[j]))
        assert (dot(v[i], v[j]) == (0,0)) == ((i,j) in pairs)
    assert B == [t for t in combinations(rays,3) if set(combinations(t,2)) <= pairs]
    assert Counter(x for t in B for x in t) == Counter({i: 1 if i<2 else 2 for i in rays})
    c = dot(v[0], v[1])
    assert mul((9,0),mul(c,c)) == mul(dot(v[0],v[0]),dot(v[1],v[1]))

    def visit(selected):
        t = next((t for t in B if selected.isdisjoint(t)), None)
        if t is None:
            yield int(0 in selected), int(1 in selected)
        else:
            for i in t:
                if all(tuple(sorted((i,j))) not in pairs for j in selected):
                    yield from visit(selected | {i})

    counts = Counter(visit(set()))
    assert counts == {(0,0): 14, (1,1): 4}
    print(counts)


if __name__ == '__main__':
    assert __debug__
    check()
