"""Generate and check the active mixed-pair obstructions of 106c."""

from collections import Counter
from pathlib import Path
import sys

from golden import (O, U, P, ZERO, sign, root, add, neg, mul, plus, scale,
                    dot, cross, common, normal, perpendicular, support)


def generator():
    # Keep the canonical generation of 047. In addition to four-cycles,
    # exclude triangles when joining a new vertex to an old subset.
    text = (Path(__file__).resolve().parents[1] / "interior/generate.cpp").read_text()
    for old, new in [
        ("#define KS_INTERIORS 11", "#define KS_INTERIORS 14"),
        ("s&common[i]", "s&(common[i]|g[i])"),
        ("if(s && (Limit <= 11 || n == Limit))", "if(d>=2)"),
    ]:
        assert text.count(old) == 1
        text = text.replace(old, new)
    print(text)


def graph(word):
    n = ord(word[0]) - 63
    edges = [set() for _ in range(n)]
    t = 0
    for i in range(n):
        for j in range(i):
            if (ord(word[1+t//6])-63) >> (5-t%6) & 1:
                edges[i].add(j)
                edges[j].add(i)
            t += 1
    return edges


def equation(x, y):
    return dot(x[0], y[0]), add(dot(x[0], y[1]), dot(x[1], y[0])), dot(x[1], y[1])


def roots(a, b, c):
    """Solve a*s^2+b*s*t+c*t^2=0.

    A row (d,s,t) gives the parameter (s + sqrt(d), t). At an
    irreducible quadratic it suffices to check one of the conjugates.
    """
    assert (a, b, c) != ZERO
    if a == O:
        yield O, U, O
        if b != O:
            yield O, neg(c), b
    else:
        d = add(mul(b, b), neg(mul((4, 0), mul(a, c))))
        if sign(d) < 0:
            return
        t = mul((2, 0), a)
        if (w := root(d)) is None:
            yield d, neg(b), t
        else:
            for z in {w, neg(w)}:
                yield O, add(neg(b), z), t


def replay(word, poles):
    """Use a fresh spanning tree and exact arithmetic over the integers."""
    edges = graph(word)
    n = len(edges)
    vectors = [None]*n
    p = P[poles[0]]
    r = common(p, P['h' if poles[0] == 'c' else 'c'])
    vectors[0] = r, common(r, p)
    while None in vectors:
        size = vectors.count(None)
        for i, t in enumerate(vectors):
            if t is not None:
                continue
            j = next((j for j in edges[i] if vectors[j] is not None), None)
            if j is not None:
                vectors[i] = tuple(cross(x, P[poles[i]]) for x in vectors[j])
        assert vectors.count(None) < size
    forms = [equation(x, vectors[j]) for i, x in enumerate(vectors)
             for j in edges[i] if j < i and equation(x, vectors[j]) != ZERO]
    assert forms
    for d, s, t in roots(*forms[0]):
        placed = []
        for i, (x, y) in enumerate(vectors):
            a = plus(scale(s, x), scale(t, y))
            b = x if d != O else ZERO
            if a == b == ZERO:
                break
            v = normal(d, (a, b))
            if v[1] == ZERO and v[0] in P.values():
                break
            if v in placed or poles[i] not in support(v):
                break
            if any(perpendicular(d, v, w) != (j in edges[i])
                   for j, w in enumerate(placed)):
                break
            placed.append(v)
        else:
            yield d, placed


def check():
    tests = Counter()
    valid = Counter()
    masks = set()
    for line in sys.stdin:
        word, poles, mates = line.split()
        n = len(poles)
        tests[n] += 1
        for d, positions in replay(word, poles):
            assert d == O and n == 14
            valid[word] += 1
            masks.add("".join(sorted(set(poles))))
    print("Exact tests", sorted(tests.items()))
    print("Geometric", sorted(valid.items()))
    print("Pole sets", len(masks))
    assert tests == {12: 366, 14: 7468}
    assert sum(valid.values()) == 108 and len(masks) == 24


if __name__ == "__main__":
    if sys.argv[1:] == ["--generator"]:
        generator()
    else:
        assert len(sys.argv) == 1
        check()
