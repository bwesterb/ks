"""Finite certificate for 050. Standard library and a C++20 compiler."""
from functools import reduce
from itertools import combinations, permutations, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'interior'))
from completion import normal, perpendicular, copies, example

LIMIT = 32


def grid():
    # A nonzero integer d stands for sign(d) * sqrt(2) ** (abs(d)-1).
    rays = {}

    def add(x, family, k, i):
        rays.setdefault(normal(x), (family, k, i))

    for i in range(3):
        add([int(i == j) for j in range(3)], 'axis', 0, i)
    for k in range(5):
        for i in range(3):
            j, h = (i+1) % 3, (i+2) % 3
            for sign in [1, -1]:
                v = [0]*3
                v[j], v[h] = 1+k, sign
                add(v, 'plane', k, i)
                v[j], v[h] = 1, -sign*(1+k)
                add(v, 'plane', k, i)
    for k in [0, 1, 2, -2, -1, 3, 4]:
        for i in range(3):
            for f, g in product([-1, 1], repeat=2):
                v = [1+int(j == i)*k-min(0, k) for j in range(3)]
                v[1] *= f
                v[2] *= g
                add(v, 'interior', k, i)
    return list(rays), list(rays.values())


V, LABEL = grid()
N = len(V)
INDEX = {x: i for i, x in enumerate(V)}
EDGES = [(i, j) for i, j in combinations(range(N), 2) if perpendicular(V[i], V[j])]
ADJ = [set() for _ in V]
for i, j in EDGES:
    ADJ[i].add(j)
    ADJ[j].add(i)
BASES = [(i, j, h) for i, j in EDGES for h in sorted(ADJ[i] & ADJ[j]) if h > j]
assert (N, len(EDGES), len(BASES)) == (133, 366, 74)
PERMS = [[INDEX[normal((x[p[0]], f*x[p[1]], g*x[p[2]]))] for x in V]
         for p in permutations(range(3)) for f, g in product([-1, 1], repeat=2)]
assert all(len(set(p)) == N for p in PERMS)
for block in EDGES + BASES:
    assert len({LABEL[x][1] % 2 for x in block if x >= 9}) <= 1


def bits(m):
    while m:
        yield (m & -m).bit_length()-1
        m &= m-1


def mask(indices):
    return sum(1 << i for i in indices)


def subset(a, b):
    return not a & ~b


def minimal(options):
    kept = []
    for p in sorted(set(options), key=lambda a: (a.bit_count(), a)):
        if not any(subset(q, p) for q in kept):
            kept.append(p)
    return tuple(kept)


def permute(p, m):
    return mask(p[i] for i in bits(m))


def forced():
    result = []
    for i, (family, level, _) in enumerate(LABEL):
        if i < 9:
            result.append(1 << i)
            continue
        options = [mask(b) for b in BASES if i in b]
        if family != 'plane' or level < 3:
            options = [b | (1 << j) for b in options for j in ADJ[i] if not b >> j & 1]
        assert options
        result.append(reduce(int.__and__, options))
    return result


IMPLIED = forced()


def close(m):
    while True:
        t = reduce(int.__or__, (IMPLIED[i] for i in bits(m)), 0)
        if t == m:
            return t
        m = t


def violations(c):
    return ([e for e in EDGES if all(c[i] for i in e)] +
            [b for b in BASES if not any(c[i] for i in b)])


def split(core):
    # For one choice on the first nine rays, verify and separate
    # the tests into two families, one for each parity.
    parts = [set(), set()]
    for line in (HERE/'assignments.txt').read_text().splitlines():
        assert len(line) == N+2 and set(line) <= set('01')
        c = list(map(int, line))
        assert sum(c[:3]) == 1
        a = c.index(1)
        for i, (family, k, h) in enumerate(LABEL):
            if family == 'plane' and k in (3, 4):
                bit = c[N+k-3]
                assert c[i] == (a != h and (abs(V[i][a]) > 1) == bool(bit))
        bad = violations(c)
        for p in PERMS:
            if mask(p[x] for x in range(9) if c[x]) != core:
                continue
            for parity in range(2):
                parts[parity].add(tuple(sorted(
                    mask(p[i] for i in block) for block in bad
                    if max(block) >= 9 and LABEL[max(block)][1] % 2 == parity)))
    assert all(parts)
    return parts


def blockers(tests):
    # Unions of one wholly present violation per test. Discard
    # supersets after each step and keep only sets of at most 32.
    rows = sorted(set(minimal(close(x) for x in row) for row in tests),
                  key=lambda r: (len(r), r))
    sol = (0,)
    for row in rows:
        nxt = []
        for x in sol:
            if any(subset(m, x) for m in row):
                nxt.append(x)
            else:
                nxt.extend(m | x for m in row if (m | x).bit_count() <= LIMIT)
        sol = minimal(nxt)
        if not sol:
            break
    return sol


def rules():
    for core in (321, 257, 1):
        outside = [mask(b) for b in EDGES + BASES
                   if max(b) < 9 and (core & mask(b)).bit_count() == (2 if len(b) == 2 else 0)]
        even, odd = map(blockers, split(core))
        row = minimal(outside + list(even) + list(odd))
        print('core', core, 'even', len(even), 'odd', len(odd), 'combined', len(row),
              flush=True)
        seen = set()
        for p in PERMS:
            key = permute(p, core)
            if key not in seen:
                seen.add(key)
                yield tuple(sorted(permute(p, m) for m in row))


def show(row):
    assert all(0 <= m < 1 << N for m in row)
    return ' '.join(map(str, [len(row)] +
                        [m >> k & ((1 << 64)-1) for m in row for k in (0, 64, 128)]))


def verify():
    rows = list(rules())
    ck = example('ck31')
    assert len(ck) == 31
    targets = sorted({mask(INDEX[x] for x in s) for s in copies(ck)})
    print(len(rows), 'rows and', len(targets), 'target copies', flush=True)
    stream = '\n'.join([str(len(rows)), *map(show, rows), show(targets)]) + '\n'
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'verify'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        HERE/'cover.cpp', '-o', exe], check=True)
        subprocess.run([exe, str(LIMIT)], input=stream, text=True, check=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
