"""101zu. Exact arithmetic in Z[t]/(t^4+3t^2-1) for the 19-ray example."""
from functools import reduce
from itertools import combinations


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def neg(x):
    return tuple(-a for a in x)


def mul(x, y):
    p = [0]*7
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            p[i+j] += a*b
    for k in (6, 5, 4):
        p[k-4] += p[k]
        p[k-2] -= 3*p[k]
    return tuple(p[:4])


def prod(xs):
    return reduce(mul, xs)


def det(u, v, i):
    j, k = (i+1) % 3, (i+2) % 3
    return add(mul(u[j], v[k]), neg(mul(u[k], v[j])))


def cross(u, v):
    return tuple(det(u, v, i) for i in range(3))


O = (0, 0, 0, 0)
I = (1, 0, 0, 0)
t = (0, 1, 0, 0)
w = (0, 2, 0, 1)
R = add(I, mul(t, t))


def dual(x):
    return x[0], x[1], mul(R, x[2])


def dot(x, y):
    return add(*map(mul, x, dual(y)))


def example():
    X, Y, E = (I, O, O), (O, I, O), (O, O, I)
    H, J = (I, t, O), (neg(t), I, O)
    D, M = (I, w, O), (neg(w), I, O)
    rays = [X, Y, E, H, J, D, M]
    for h, label in ((J, X), (H, D)):
        for s in (I, neg(I)):
            x = tuple(mul(s, u) for u in h[:2])+(I,)
            b = cross(dual(x), dual(label))
            y = cross(dual(x), dual(b))
            rays.extend((x, b, y))
    assert len(rays) == 19
    assert all(cross(x, y) != (O, O, O) for x, y in combinations(rays, 2))
    pairs = {(i, j) for i, j in combinations(range(19), 2)
             if dot(rays[i], rays[j]) == O}
    triples = [v for v in combinations(range(19), 3)
               if all(pair in pairs for pair in combinations(v, 2))]
    assert len(pairs) == 31 and len(triples) == 9
    for v in triples:
        # Clear the three fourth powers of the norms.
        terms = []
        for i in v:
            p = prod(dot(rays[i], a) for a in (E, X, Y, D))
            q = prod(dot(rays[j], rays[j]) for j in v if i != j)
            terms.append(prod((p, q, q)))
        assert add(*terms) == O
    print(len(rays), len(pairs), len(triples))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    example()
