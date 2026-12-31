"""049zzk. Exclude every 18-graph left by the angular test."""
from itertools import combinations
import sys
from sympy import QQ, groebner

from critical_seventeen import X, Y, Z, R, x, y, z, chart, graphs, reduce_system
from path_polynomials import dot, equations, norm


def obstruction(g, key):
    assert len(g) == 18
    _, steps = chart(g, key)
    O, I = R.zero, R.one
    eq = [f.as_expr() for f in equations(key, steps, (O, I, z, x, y))]
    B = reduce_system(eq, (Z, X, Y) if len(key) == 5 else (X, Y))
    if B == [1]:
        return "unit"
    U = groebner(B, Z, X, Y, domain=QQ)
    a, b, u, *extra, v = key
    r = {a: (I, O, O), b: (O, I, O), u: (O, I, I), v: (I, O, I)}
    if extra:
        r[extra[0]] = (O, z, I)
    for i, j, k, _ in steps:
        r[i] = norm(r[j], r[k], x, y)
    for i, j in combinations(range(len(g)), 2):
        if g[i] >> j & 1:
            continue
        p = dot(r[i], r[j], x, y)
        if not p or U.reduce(p.as_expr())[1] == 0:
            return f"extra edge {i} {j}"
    raise AssertionError((g, key, B))


if __name__ == "__main__":
    for i, (g, key) in enumerate(graphs("critical_alignment.txt", sys.stdin)):
        print(i, obstruction(g, key))
