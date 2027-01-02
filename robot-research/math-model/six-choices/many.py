"""097e. Six selected centres, with several interior to the missed basis."""
from itertools import permutations, product, combinations, combinations_with_replacement
from functools import lru_cache
import sys

E = list(combinations(range(4), 2))
lab = [a ^ b for a, b in E]
sig = [(1 if a == 0 else -1)*(a ^ b) for a, b in E]
P = list(permutations(range(4)))


@lru_cache(None)
def trans(e, p):
    return E.index(tuple(sorted(p[v] for v in E[e])))


@lru_cache(None)
def star_options(m, c):
    # At a selected interior in octant c, give the labels of its
    # sides and the omitted octants of its entirely interior bases.
    out = []
    for h in range(min(m, 3)+1):
        for side in combinations(range(1, 4), h):
            for O in combinations_with_replacement([x for x in range(4) if x != c], m-h):
                out.append((c, side, O))
    return out


@lru_cache(None)
def transform_star(f, g):
    c, U, O = f
    return (g[c], tuple(sorted(g[0] ^ g[i] for i in U)), tuple(sorted(g[i] for i in O)))


def options(t, h, lo, hi, *, vacancy=None):
    # 097l uses seven centres and specifies the number of ordinary
    # rays on the missed basis. Otherwise keep the six-centre search.
    size = 6 if vacancy is None else 7
    if vacancy is not None:
        assert (t, lo, hi) == (13, 1, 2) and vacancy in (0, 1, 2)
    b = size-h
    degrees = [u for u in product(range(lo, min(t-10, hi)+1), repeat=size) if sum(u) == t-1]
    old_cap = t-11 if vacancy is None else 1
    for colours in combinations_with_replacement(range(4), h):
        tables = {g: tuple(sorted(g[c] for c in colours)) for g in P}
        if min(tables.values()) < colours:
            continue
        perms = [g for g, v in tables.items() if v == colours]
        for X in combinations_with_replacement(range(6), b):
            if len(set(lab[e] for e in X)) != 3:
                continue
            if min(tuple(sorted(trans(e, g) for e in X)) for g in perms) < X:
                continue
            p1 = [g for g in perms if tuple(sorted(trans(e, g) for e in X)) == X]
            for R, Q in product(degrees, product((0, 1), repeat=b)):
                if any(sum(q for e, q in zip(X, Q) if lab[e] == i) > old_cap
                       for i in range(1, 4)):
                    continue
                if any(not any(lab[e] == i and m > q for e, m, q in zip(X, R, Q))
                       for i in range(1, 4)):
                    continue
                if vacancy is not None and (sum(Q) != vacancy or
                                            any(q and m != 2 for m, q in zip(R, Q))):
                    continue
                K = tuple((e, q, m) for e, q, m in zip(X, Q, R))
                acts = {g: tuple(sorted((trans(e, g), q, m) for e, q, m in K)) for g in p1}
                if min(acts.values()) < K:
                    continue
                p2 = [g for g, v in acts.items() if v == K]
                # Mark the closed-octant choices missed by at least one basis.
                tagged = set()
                for e, q, m in K:
                    if m > q:
                        tagged.update((lab[e], z) for z in range(4) if z not in E[e])
                for D in product(*(star_options(m, c) for m, c in zip(R[b:], colours))):
                    if tuple(sorted(D)) != D:
                        continue
                    if vacancy is not None:
                        totals = [sum(m-q for e, q, m in K if lab[e] == j)
                                  + sum(j in U for c, U, O in D) for j in range(1, 4)]
                        if max(totals) > 6-vacancy:
                            continue
                    misses = set(tagged)
                    for c, U, O in D:
                        for i in U:
                            misses.update((i, z) for z in range(4) if z not in (c, c ^ i))
                        misses.update((i, z) for i in range(1, 4) for z in O)
                    if len(misses) < 12:
                        continue
                    a = {g: tuple(sorted(transform_star(f, g) for f in D)) for g in p2}
                    if min(a.values()) < D:
                        continue
                    yield K, D, [g for g, v in a.items() if v == D]


def slots(D):
    # Ordered D-side positions by occurrence (centre, label).
    L = []
    for j, (c, U, O) in enumerate(D):
        for i in U:
            z = i if c in (0, i) else -i
            L.append((j, i, z))
    return L


@lru_cache(None)
def matchings(legs, target):
    return tuple(p for p in permutations(range(len(legs))) if tuple(target[i] for i in p) == legs)


def actions(K, D, acts, L):
    b = len(K)
    for g in acts:
        trk = tuple((trans(e, g), q, m) for e, q, m in K)
        trD = tuple(transform_star(f, g) for f in D)
        for u, v in product(matchings(trk, K), matchings(trD, D)):
            trL = tuple(next(i for i, f in enumerate(L) if f[:2] == (v[w], g[0] ^ g[j]))
                        for w, j, z in L)
            yield g, u + tuple(b+i for i in v), trL


def links(t, K, D, acts):
    L = slots(D)
    b = len(K)
    U = list(actions(K, D, acts, L))

    # Old partners indexed 0..b-1, new ones indexed b + first use.
    def walk(k, used):
        if k == len(L):
            reach = []
            for g, p, w in U:
                hit = [None]*k
                for i, z in enumerate(used):
                    hit[w[i]] = p[z] if z < b else b + min(w[j] for j, jz in enumerate(used)
                                                            if jz == z)
                hit = tuple(hit)
                if hit < used:
                    return
                if hit == used:
                    reach.append((g, p))
            yield used, reach
            return
        j, i, z = L[k]
        ways = [a for a, (e, q, m) in enumerate(K) if q and sig[e] == -z]
        ways.extend(a for q, a in enumerate(used) if a == b+q and L[q][2] == z)
        ways.append(b+k)
        for a in ways:
            if used.count(a) + (a < b) >= t-10:
                continue
            yield from walk(k+1, used+(a,))

    yield from walk(0, ())


def rows(K, D, U):
    r = []
    for j, (e, q, m) in enumerate(K):
        for _ in range(m-q):
            r.append((j, 0, 0, E[e]))
    b = len(K)
    for (j, i, z), w in zip(slots(D), U):
        r.append((b+j, z, w, (D[j][0] ^ i,)))
    for j, (c, S, O) in enumerate(D):
        for omit in O:
            r.append((b+j, 0, 0, tuple(x for x in range(4) if x not in (c, omit))))
    return r


def transformations(r, acts):
    # Centre and octant slots identify a row type. An interior
    # centre can have just one side per label.
    q = tuple((j, w) for j, a, k, w in r)
    groups = sorted(set(q))
    target = {z: tuple(j for j, x in enumerate(q) if x == z) for z in groups}
    for g, p in acts:
        trr = tuple((p[i], tuple(sorted(g[u] for u in w))) for i, w in q)
        assert sorted(trr) == sorted(q)
        source = [tuple(j for j, x in enumerate(trr) if x == z) for z in groups]
        for batch in product(*(permutations(target[z]) for z in groups)):
            row = [0]*len(q)
            for src, dst in zip(source, batch):
                for i, j in zip(src, dst):
                    row[i] = j
            yield g, tuple(row)


def generate(t, h, lo, hi):
    count, seen = 0, 0
    for K, D, acts in options(t, h, lo, hi):
        seen += 1
        for U, group in links(t, K, D, acts):
            r = rows(K, D, U)
            images = list(transformations(r, group))
            assert images[0] == (tuple(range(4)), tuple(range(len(r))))
            print(len(r), len(K), *(x for item in K for x in item), *(f[0] for f in D))
            for i, a, z, w in r:
                print(i, a, z, ''.join(str(u) for u in w))
            print(len(images))
            for g, v in images:
                print(*g, *v)
            count += 1
    print('forms before and after links', seen, count, file=sys.stderr)


if __name__ == '__main__':
    h = int(sys.argv[1])
    assert h in (2, 3)
    generate(12, h, 1, 2)
