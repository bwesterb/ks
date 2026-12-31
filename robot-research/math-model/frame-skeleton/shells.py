"""Verify the finite parts of 061b. Run with Python 3 and a C++20 compiler."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def ray(a):
    d = gcd(*a)
    if next(i for i in a if i) < 0:
        d = -d
    return tuple(i // d for i in a)


def normal(x, y):
    return ray(tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3)))


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def orbit(a):
    return sorted({ray(tuple(t*u for t, u in zip(x, signs))) for x in permutations(a)
                   for signs in product((-1, 1), repeat=3)})


def mask(indices):
    return sum(1 << i for i in indices)


def bits(m):
    while m:
        yield (m & -m).bit_length() - 1
        m &= m-1


V = sum(map(orbit, ((1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 1), (2, 1, 0))), [])
Z = orbit((5, 2, 1))
H = orbit((0, 5, 1)) + orbit((0, 5, 2))
W = orbit((1, 5, 13)) + orbit((2, 5, 29))
R = V + Z
PERMS = [[R.index(ray(tuple(x[i]*t for i, t in zip(p, (*s, 1))))) for x in R]
         for p in permutations(range(3)) for s in product((-1, 1), repeat=2)]


def geometry():
    assert (len(V), len(Z), len(H), len(W)) == (37, 24, 24, 48)
    assert len(set(R+H+W)) == 133
    small = sorted((a, b, c) for a in range(1, 11) for b in range(a, 11)
                   for c in range(b, 3*a*b) if a*a+b*b+c*c == 3*a*b*c)
    assert small == [(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13), (2, 5, 29)]
    for x in V:
        if all(x):
            assert all(dot(x, y) for y in W)
    assert all(dot(x, y) for x, y in combinations(Z, 2))
    assert all(dot(x, y) for x, y in combinations(W, 2))
    for z in Z:
        near = [x for x in V if not dot(x, z)]
        assert len(near) == 2 and not dot(*near)
        assert sum(not dot(z, w) for w in W) == 2
        assert sum(not dot(z, h) for h in H) == 2
    for w in W:
        left = [x for x in R+H if not dot(x, w)]
        assert len(left) == 2 and left[0] in Z and left[1] in H and not dot(*left)
    for h in H:
        assert sum(not dot(z, h) for z in Z) == 2
        assert sum(not dot(w, h) for w in W) == 2
        assert sum(not dot(h, t) for t in H) == 1
    assert len(PERMS) == 24
    assert all(sorted(p[:37]) == list(range(37)) and
               sorted(p[37:]) == list(range(37, 61)) for p in PERMS)


def constraints(x):
    edges = [(i, j) for i, j in combinations(range(len(x)), 2) if not dot(x[i], x[j])]
    adj = [set() for a in x]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    bases = [(i, j, k) for i, j in edges for k in sorted(adj[i] & adj[j]) if k > j]
    return edges, adj, bases


def search():
    edges, _, bases = constraints(R)
    assert (len(edges), len(bases)) == (138, 46)
    data = [*map(mask, edges), *map(mask, bases)]
    for k in range(3):
        cap = mask(i for i, v in enumerate(R) if 2*v[k]**2 > dot(v, v))
        pairs = [(i, j) for i, j in edges if 3 <= i < j < 9 and V[i][k]]
        assert len(pairs) == 2 and (cap & 7).bit_count() == 1
        data.extend(cap | mask(x) for x in product(*pairs))
    for p in PERMS:
        data.extend(p)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'shells'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        HERE/'shells.cpp', '-o', exe], check=True)
        result = subprocess.run([exe], input=' '.join(map(str, data))+'\n',
                                text=True, stdout=subprocess.PIPE, check=True)
    records = []
    for line in result.stdout.splitlines():
        lo, hi = map(int, line.split())
        records.append(lo | hi << 64)
    assert len(records) == 21
    return records


def colourable(x):
    _, adj, bases = constraints(x)
    a = list(map(mask, adj))
    b = list(map(mask, bases))

    def solve(chosen, banned):
        unmet = [m & ~banned for m in b if not m & chosen]
        if not unmet:
            return True
        return any(solve(chosen | (1 << i), banned | a[i])
                   for i in bits(min(unmet, key=int.bit_count)))

    return solve(0, 0)


def targets():
    path = HERE.parents[1]/'experiments'/'local-minimality'/'ck31.txt'
    d, *rows = path.read_text().splitlines()
    assert int(d) == 2
    ck31 = []
    for line in rows:
        a = list(map(int, line.split()))
        assert len(a) == 6 and not any(a[1::2])
        ck31.append(ray(a[::2]))
    ck33 = [x for x in V if x[0] or 2 not in map(abs, x)]
    out = {}
    for x, n, edges, bases in ((ck31, 31, 71, 17), (ck33, 33, 76, 20)):
        assert len(set(x)) == len(x) == n
        e, _, b = constraints(x)
        assert (len(e), len(b)) == (edges, bases)
        assert not colourable(x)
        assert all(colourable(x[:i]+x[i+1:]) for i in range(n))
        for p in PERMS:
            out[mask(p[V.index(v)] for v in x)] = n
    assert Counter(out.values()) == {31: 6, 33: 3}
    return out


def pairings(z, flags):
    # At equality each new plane normal serves two different z's.
    possible = [(h, {x for x in z if not dot(x, h)}) for h in H]
    possible = [(h, s) for h, s in possible if len(s) == 2]
    for grouped in combinations(possible, len(z)//2):
        if set().union(*(s for _, s in grouped)) != z:
            continue
        planes = [h for h, _ in grouped]
        children = []
        for h, s in grouped:
            for x in s & flags:
                w, = [v for v in W if not dot(v, x) and not dot(v, h)]
                children.append(w)
        assert len(set(children)) == len(flags)
        yield planes, children


def tail(x):
    # With at most two unspecified rays, each needs two neighbours in x.
    # Restrict to planes or integral Markov interiors, and test actual degrees.
    existing = set(x)
    candidates = sorted({normal(u, v) for u, v in combinations(x, 2)} - existing)
    candidates = [v for v in candidates if not all(v) or
                  dot(v, v) == abs(3*v[0]*v[1]*v[2])]
    for u, v in combinations(candidates, 2):
        y = x + [u, v]
        _, adj, bases = constraints(y)
        if min(map(len, adj)) < 3 or len(set().union(*bases)) != len(y):
            continue
        assert colourable(y)


def verify():
    geometry()
    copies = targets()
    stats = Counter()
    for rec in search():
        known = next((n for t, n in copies.items() if not t & ~rec), None)
        if known:
            stats[known] += 1
            continue
        v = [V[i] for i in range(37) if rec >> i & 1]
        z = {Z[i] for i in range(24) if rec >> (37+i) & 1}
        f = {Z[i] for i in range(24) if rec >> (61+i) & 1}
        assert f <= z and len(z) >= 4 and len(z) % 2 == 0
        assert len(v) + len(z)*3//2 + len(f) + 2*bool(f) == 33
        stats['marked' if f else 'unmarked'] += 1
        for h, w in pairings(z, f):
            stats['partitions'] += 1
            # A plane without a child in a side needs its mate.
            if any(not any(not dot(a, b) for b in h+w) for a in h):
                continue
            x = v + sorted(z) + h + w
            stats['supported'] += 1
            if f:
                assert len(x) == 31
                tail(x)
            else:
                assert len(x) == 33 and colourable(x)
    print(stats)
    print('All checks passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
