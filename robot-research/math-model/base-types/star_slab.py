"""Exact slab certificate for the six rays on a five-pair path in 056br2."""
from math import isqrt

D = 1 << 19


def cross(x, y):
    (a, b, c), (d, e, f) = x, y
    return b*f-c*e, c*d-a*f, a*e-b*d


def vectors(p, u):
    """Integer triples proportional to (X, U, V) dot products at p/D,u/D."""
    return [
        (p*u, p*D, -u*u),                         # 12
        (p**2*u, -u*u*D, p**3),                  # 23
        (p**3*u*D, p**5, -u*u*D**3),             # 34
        (p**3*u, p**3*D, -u*u*D**2),             # 14
        (p**4*u, -u*u*D**3, p**5),               # 25
        (p**4*u*D**2, -u*u*D**5, p**7),          # 45
    ]


def propose(l, h, x, y):
    """Heuristic directions only. Every certificate goes through proves()."""
    yield 1, 0, 0
    p, u = (l+h)//2, (x+y)//2
    v = []
    for z, f, g in vectors(p, u):
        m = (D*D-p*p)*z*z + D*D*(f*f+g*g) - 2*D*p*f*g
        r = isqrt(m)
        v.append(tuple((i << 80)//r for i in (z, f, g)))
    for i, j, k in [(1, 2, 5), (0, 1, 2), (0, 1, 5)]:
        a, b, c = v[i], v[j], v[k]
        for s, t in [(1, 1), (-1, -1), (1, -1)]:
            yield cross([r-s*w for r, w in zip(a, b)],
                        [r-t*w for r, w in zip(a, c)])


def proves(box, n):
    l, h, x, y = box
    a, b, c = n
    q = l if b*c >= 0 else h
    nr = (a*a+b*b+c*c)*D + 2*q*b*c
    if nr <= 0:
        return False
    # Lower bound on (1-p²) times squared length, with scale D².
    for low, high in zip(vectors(l, x), vectors(h, y)):
        z, f, g = map(abs, low)
        m = (D*D-h*h)*z*z + D*D*(f*f+g*g) + 2*l*D*f*g
        lo = sum(min(k*i, k*j) for k, i, j in zip(n, low, high))
        hi = sum(max(k*i, k*j) for k, i, j in zip(n, low, high))
        if 400*D*(D*D-l*l)*max(lo*lo, hi*hi) > 37*nr*m:
            return False
    return True


def run():
    todo = [(D//4, 3*D//4, 0, D)]
    done = 0
    while todo:
        box = todo.pop()
        l, h, x, y = box
        if x*D > h*h:
            continue
        if any(proves(box, n) for n in propose(*box)):
            done += 1
            continue
        if h-l >= y-x:
            m = (l+h)//2
            assert l < m < h, box
            todo.extend(((l, m, x, y), (m, h, x, y)))
        else:
            m = (x+y)//2
            assert x < m < y, box
            todo.extend(((l, h, x, m), (l, h, m, y)))
    print('boxes verified', done)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
