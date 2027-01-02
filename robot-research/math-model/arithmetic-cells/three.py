"""Check the three-adic labelling, and decode the output of three.cpp."""
from itertools import combinations
from pathlib import Path
import sys
from cells import G, Cell, cut, dot, ids, mask, primitive, rotate

axes = [tuple(int(i == j) for j in range(3)) for i in range(3)]
W = [(1, 1, 1)] + [tuple(1 if i == j else -1 for j in range(3))
                    for i in range(3)]
D = [[primitive(tuple(x * (-2 if i == j else 1)
                      for j, x in enumerate(w))) for i in range(3)] for w in W]


def bundle(i, sign):
    u = axes[(i + 1) % 3]
    v = axes[(i + 2) % 3]
    return [primitive(tuple(a * x + sign * b * y for x, y in zip(u, v)))
            for a, b in ((1, -1), (1, 2), (2, 1))]


P = sum((bundle(i, 1) for i in range(3)), [])
T = sum((bundle(i, -1) for i in range(3)), [])


def check():
    all_rays = axes + list(map(primitive, W)) + sum(D, []) + P + T
    assert len(all_rays) == len(G) and set(all_rays) == G
    pairs = set(combinations(axes, 2))
    for j in range(9):
        pairs.add((axes[j // 3], P[j]))
        pairs.add((axes[j // 3], T[j]))
        pairs.add((P[j], T[3 * (j // 3) + (0, 2, 1)[j % 3]]))
    for h, w in enumerate(W):
        ports = [P[l] if h == 0 or h == l // 3 + 1 else T[l] for l in range(9)]
        H, J = cut(w)
        assert set(ports) == J and H == J | {primitive(w)} | set(D[h])
        assert all(rotate(x, w) == x for x in H - J)
        for i in range(3):
            c, d = ports[3 * i], D[h][i]
            pairs.update(combinations((w, c, d), 2))
            u, v = ports[3 * ((i + 2) % 3) + 1], ports[3 * ((i + 1) % 3) + 2]
            pairs.update(((d, u), (d, v)))
            assert rotate(c, w) == c and rotate(u, w) == v and rotate(v, w) == u
    actual = {frozenset((x, y)) for x, y in combinations(G, 2) if not dot(x, y)}
    assert len(pairs) == len(actual)
    assert {frozenset(map(primitive, edge)) for edge in pairs} == actual
    print(len(G), "rays,", len(actual), "pairs checked")


def decode(lines):
    g = Cell(3)
    g.single()
    out = []
    for line in lines:
        if not line.startswith("equality "):
            continue
        p, t, a, *arms = map(int, line.split()[1:])
        assert len(arms) == 4 and all(e.bit_count() == 2 for e in arms)
        actual = [P[i] for i in ids(p)] + [T[i] for i in ids(t)]
        actual += [axes[i] for i in ids(a)] + list(map(primitive, W))
        for h, e in enumerate(arms):
            actual += [D[h][i] for i in ids(e)]
        assert len(set(actual)) == len(actual) == 31
        out.append(mask(g.V.index(x) for x in actual))
    assert len(out) == 6 and set(out) == g.copies()
    print("All six results are Conway-Kochen in the central cell.")


if __name__ == "__main__":
    check()
    decode(Path(sys.argv[1]).read_text().splitlines())
