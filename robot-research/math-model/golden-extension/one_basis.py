"""One unsupported ray on one basis, see 106e. Run with assertions."""

from collections import Counter
from functools import cache
from itertools import combinations as choose
import sys

from golden import (O, ZERO, P, add, neg, mul, sign, root, plus, scale, dot,
                    cross, common, mate, support, normal, perpendicular, bases)
from pairs import replay


def old_colourings():
    edges = [(i, j) for i, j in choose(P, 2) if dot(P[i], P[j]) == O]
    for m in range(1 << 13):
        s = "".join(i for k, i in enumerate(P) if m >> k & 1)
        if any(i in s and j in s for i, j in edges):
            continue
        if all(set(s) & set(t) for t in "chl dim ghk gij".split()):
            yield s


Q = list(old_colourings())
assert len(Q) == 30
FULL = (1 << len(Q)) - 1
MASKS = {p: sum(1 << i for i, s in enumerate(Q) if p in s) for p in P}


def mask(x):
    z = 0
    for p in x:
        z |= MASKS[p]
    return z


def check_extra_edge():
    tests = Counter()
    valid = Counter()
    for line in sys.stdin:
        word, poles, mates = line.split()
        tests[len(poles)] += 1
        for d, positions in replay(word, poles):
            assert d == O
            valid[len(poles)] += 1
    print("Extra edge", sorted(tests.items()), sorted(valid.items()))
    assert tests == {8: 28, 9: 192, 10: 3084, 11: 2086}
    assert valid == {10: 16, 11: 26}


def survivors(d, outsiders):
    """Mask of pole colourings extending over these outsiders."""
    v = sorted(outsiders)
    n = len(v)
    labels = [support(x) for x in v]
    edges = {(i, j) for i, j in choose(range(n), 2) if perpendicular(d, v[i], v[j])}
    triples = [(i, j, k) for i, j, k in choose(range(n), 3)
               if (i, j) in edges and (j, k) in edges and (i, k) in edges]
    mixed = [(i, j, p) for i, j in edges for p in set(labels[i]) & set(labels[j])]
    single = [i for i in range(n) if len(labels[i]) == 2 and
              dot(*(P[p] for p in labels[i])) == O]
    allowed = 0
    for q in range(1 << n):
        chosen = {i for i in range(n) if q >> i & 1}
        if any(i in chosen and j in chosen for i, j in edges):
            continue
        if not all(chosen.intersection(t) for t in triples):
            continue
        live = FULL
        for i in chosen:
            live &= ~mask(labels[i])
        for i, j, p in mixed:
            if not {i, j} & chosen:
                live &= MASKS[p]
        for i in single:
            if i not in chosen:
                live &= mask(labels[i])
        allowed |= live
    return allowed


def small_remainders():
    """All possible restrictions from at most four supported outsiders."""
    D = {(common(i, j), ZERO) for i, j in choose(P.values(), 2)} - {(x, ZERO) for x in P.values()}
    C = {x for x in D if dot(*(P[p] for p in support(x))) == O}
    assert len(D) == 18 and len(C) == 11
    assert all(not perpendicular(O, x, y) for x, y in choose(C, 2))
    for d, table in bases().items():
        groups = {tuple(sorted(t)) for row in table.values() for t in row}
        if d == O:
            groups.update(tuple(sorted([x] + [mate(d, p, x) for p in support(x)])) for x in D-C)
        for t in groups:
            yield d, set(t)
            for c in C:
                yield d, set(t) | {c}
            for x in t:
                for p in support(x):
                    y = mate(d, p, x)
                    if y[0] in P.values() and y[1] == ZERO:
                        continue
                    yield d, set(t) | {y}
    # With two mixed pairs and no group, each needs an endpoint
    # with a second support to make any old colouring fail.
    anchored = {tuple(sorted((x, mate(O, p, x)))) for x in D-C for p in support(x)}
    for a, b in choose(anchored, 2):
        yield O, set(a+b)
    # With a single mixed pair, a blocking source can also be in C.
    pairs = set(anchored)
    for c in C:
        for p in P:
            if p in support(c):
                continue
            x = mate(O, p, c)
            y = mate(O, p, x)
            if x[0] in P.values() or y[0] in P.values():
                continue
            pairs.add(tuple(sorted((x, y))))
    for t in pairs:
        for c, e in choose(C, 2):
            yield O, set(t) | {c, e}
        for c in C:
            yield O, set(t) | {c}
        yield O, set(t)


def check_small_remainders():
    lists = Counter(survivors(d, t) for d, t in small_remainders())
    assert FULL in lists
    sizes = Counter()
    for p, q in choose(P, 2):
        if dot(P[p], P[q]) == O:
            continue
        for live in lists:
            both = live & ~mask(p+q)
            assert both
            dead = {a for a in P if not both & MASKS[a]}
            sizes[len(dead)] += 1
            assert any(live >> i & 1 and (p not in s or q not in s)
                       and len(dead - set(s)) <= 2 for i, s in enumerate(Q))
    print("Remainders", sum(lists.values()), len(lists), sorted(sizes.items()))
    assert sizes == {2: 602, 3: 156, 4: 12}


@cache
def compatible(a, b):
    return a != b and dot(P[a], P[b]) != O


def profiles(n):
    """Filtered lists (support pair, matched special slots, mixed poles)."""
    for p, q in choose(P, 2):
        if not compatible(p, q):
            continue
        omit = [s for s in Q if p not in s and q not in s]
        for special in (("", p+q) if n % 2 == 0 else (p, q)):
            size = (n-2-len(special))//2

            def visit(start, word, counts):
                if len(word) == size:
                    labels = Counter(p+q+special+word+word)
                    for a in labels:
                        if labels[a] > sum(labels[b] for b in labels if compatible(a, b)):
                            return
                    if any((p not in s or q not in s) and len(set(labels)-set(s)) <= 2 for s in Q):
                        return
                    yield p+q, special, "".join(sorted(word+special))
                    return
                for i in range(start, len(P)):
                    a = chr(97+i)
                    new = [c + int(a in s) for c, s in zip(counts, omit)]
                    if n - 2*max(new) >= 12:
                        yield from visit(i, word+a, new)

            yield from visit(0, "", [0]*len(omit))


def project(x, p):
    v = P[p]
    return plus(scale(dot(v, v), x), scale(neg(dot(x, v)), v))


@cache
def trajectory(p, q, word):
    # First slot s*A + t*B with empty q. For the other orientation
    # use its common perpendicular with q, keeping the SAME s,t.
    if not word:
        a = common(P[p], P['h' if p == 'c' else 'c'])
        y = a, common(a, P[p])
        return tuple(cross(P[q], u) for u in y) if q else y
    return tuple(project(x, word[-1]) for x in trajectory(p, q, word[:-1]))


@cache
def loops(p, q, word):
    """Forms compatible with a final clash and a non-K first slot."""
    x, y = trajectory(p, q, word)
    forms = set()
    for j in range(len(word)-1):
        previous = word[j-1] if j else q or p
        if not compatible(word[-1], previous):
            continue
        u, v = trajectory(p, q, word[:j])
        a, b, c = dot(x, u), add(dot(x, v), dot(y, u)), dot(y, v)
        if a == b == c == O:
            forms.add(None)
        else:
            d = add(mul(b, b), neg(mul((4, 0), mul(a, c))))
            if sign(d) > 0 and root(d) is None:
                forms.add(normal(O, ((a, b, c), ZERO))[0])
    return frozenset(forms)


@cache
def options(p, q, forbidden_first, active):
    forms = set()

    def visit(word, remaining):
        if len(word) >= 2:
            forms.update(loops(p, q, word))
        for a in set(remaining):
            if not compatible(a, word[-1] if word else q or p):
                continue
            if not word and a == forbidden_first:
                continue
            visit(word+a, remaining.replace(a, "", 1))

    assert len(active) <= 7
    visit("", active)
    return frozenset(forms)


def works(pair, special, mixed):
    p, q = pair
    choices = {tuple(sorted(set(pair+mixed) & set(s))) for s in Q
               if p not in s or q not in s}
    for s in sorted(choices, key=lambda t: (-sum(mixed.count(i) for i in t), t)):
        active = "".join(i for i in mixed if i not in s)
        if p not in s:
            h = active.replace(p, "", 1) if p in special else active
            left = options(p, "", "" if q in special else q, h)
            if not left:
                return True
        if q not in s:
            h = active.replace(q, "", 1) if q in special else active
            right = options(p, q, "" if p in special else p, h)
            if not right:
                return True
        if p not in s and q not in s:
            if None not in left and None not in right and left.isdisjoint(right):
                return True
    return False


if __name__ == "__main__":
    check_extra_edge()
    check_small_remainders()
    for n, expected in [(14, 1880), (15, 1882), (16, 124749)]:
        total = 0
        for profile in profiles(n):
            assert works(*profile), profile
            total += 1
        print("Profiles", n, total)
        assert total == expected
