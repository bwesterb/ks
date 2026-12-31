"""057zzao. Any 27-ray family of 057zzam plus four rays is colourable."""
from itertools import combinations
from even_patterns import bases, coordinates, cross, definite, dot

U = [(0, 1, 2), (25, 26, 24), (9, 3, 11), (8, 19, 17), (15, 10, 5),
     (13, 7, 20), (16, 14, 4), (6, 12, 18), (23, 22, 21)]
V = [(u[0], U[(i+2)%9][1], U[(i+6)%9][2]) for i, u in enumerate(U)]
E = {e for t in U+V for e in combinations(sorted(t), 2)}
assert bases(E) == {tuple(sorted(t)) for t in U+V}
I = set(range(27))
shift = {x: U[(i+1)%9][k] for i in range(9) for k, x in enumerate(U[i])}
N = [{j for j in I if tuple(sorted((i, j))) in E} for i in I]
far = [I-set().union(*(N[j] for j in N[i] | {i})) for i in I]
v = coordinates(E)


def distant(t):
    return all(j in far[i] for i, j in combinations(t, 2))


def possible_triples():
    unseen = {t for t in combinations(range(27), 3) if distant(t)}
    print('distant triples', len(unseen))
    possible = set()
    orbits = 0
    while unseen:
        t = min(unseen)
        orbit = set()
        for _ in range(9):
            orbit.add(t)
            t = tuple(sorted(shift[i] for i in t))
        unseen -= orbit
        if not any(definite(dot(v[i], cross(v[j], v[k]))) for i, j, k in orbit):
            possible |= orbit
            orbits += 1
    print('remaining orbits', orbits, 'triples', len(possible))
    return possible


triples = possible_triples()
assert not any(all(t in triples for t in combinations(u, 3))
               for u in combinations(range(27), 4))
contacts = [set()] + [{i} for i in I]
contacts.extend(set(t) for t in combinations(range(27), 2) if distant(t))
contacts.extend(set(t) for t in sorted(triples))
assert len(contacts) == 289
masks = []


def colour(s):
    t = next((t for t in U+V if not set(t) & s), ())
    if not t:
        masks.append(s)
    for i in t:
        if not N[i] & s:
            colour(s | {i})


colour(set())
assert len(masks) == 45
assert all(any({p, q} <= s for s in masks)
           for p in I for q in I-N[p])
assert all(any(p in s and not t & s for s in masks)
           for t in contacts for p in I-t)
print(len(contacts), 'contact sets, both extension rules passed')


def star(t):
    if any(t <= s for s in masks):
        return True
    # Some single leaf works regardless of its contacts.
    return any(all(any(t-{p} <= s and not u & s for s in masks)
                   for u in contacts if t & u == {p}) for p in t)


assert all(star(set(t)) for t in triples)
print('all stars passed')


def path(p, q, r, t, u):
    if any(q in s and (p in s or not t & s) and (r in s or not u & s)
           for s in masks):
        return 0
    for a in contacts:
        if not {p, q} <= a or a & u or a & t != {p}:
            continue
        for b in contacts:
            if not {q, r} <= b or b & t or b & u != {r} or a & b != {q}:
                continue
            # One selected inner vertex. Its nonadjacent leaf is free.
            assert any((not a & s and (r in s or not u & s)) or
                       (not b & s and (p in s or not t & s))
                       for s in masks)
    return 1


pairs = retry = 0
for q in U[0]:
    for p, r in combinations(sorted(far[q]), 2):
        for t in contacts:
            if p not in t or q in t or r in t:
                continue
            for u in contacts:
                if r not in u or q in u or p in u or len(t & u) > 1:
                    continue
                pairs += 1
                retry += path(p, q, r, t, u)
print('all paths passed, leaf pairs', pairs, 'inner checks', retry)
