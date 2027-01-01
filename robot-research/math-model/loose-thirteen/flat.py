"""Signs, normal names and row actions for note 094."""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TRIPLES = ('012', '013', '023', '123')
SIGNS = (None, ('01', '23'), ('02', '13'), ('03', '12'))
IDENTITY = (0, 1, 2, 3)


def channels(q, cap):
    # Sign, pair (+1) or free name (negative), number of occurrences.
    for old in combinations(range(2), q):
        for n in range(int(not q and cap == 4), cap + 1 - q):
            for groups in combinations_with_replacement(list(product(range(2), (1, 2))), n):
                if q + sum(r for _, r in groups) > cap:
                    continue
                yield tuple((i, 1, 1) for i in old) + tuple(
                    (i, -k, r) for k, (i, r) in enumerate(groups, 1) for _ in range(r))


def transform(ss, pi, f):
    # The translated octant word contains 0 precisely for the first sign.
    out = [None] * 3
    for i, channel in enumerate(ss, 1):
        a = []
        for t, k, r in channel:
            word = SIGNS[i][t]
            sign = int(all(f[int(c)] != 0 for c in word))
            a.append((sign, int(k > 0), r))
        out[pi[i] - 1] = tuple(sorted(a))
    return tuple(out)


def records(q, rows):
    geom = [((0,) + p, tuple(i ^ d for i in (0,) + p))
            for p in permutations((1, 2, 3)) if tuple(q[i-1] for i in p) == q
            for d in range(4)]
    for ss in product(*(channels(x, rows - 6) for x in q)):
        ns = tuple(v for channel in ss for _, v, _ in channel)
        s = tuple(map(len, ss))
        free = sum(len({k for _, k, _ in channel if k < 0}) for channel in ss)
        n = (20 if rows == 9 else 22) - free
        p = 3 * rows - sum(s) - n
        if n < 15 or p < 0 or (rows == 10 and sum(s) < 5):
            continue
        sig = transform(ss, IDENTITY, IDENTITY)
        if any(transform(ss, *g) < sig for g in geom):
            continue
        actions = [f for pi, f in geom if transform(ss, pi, f) == sig]
        side = tuple(SIGNS[i][t] for i, ch in enumerate(ss, 1) for t, _, _ in ch)
        g = rows - len(side)
        required = ''.join(c for c in '0123' if any(
            all(c in SIGNS[i][t] for t, _, _ in ch) for i, ch in enumerate(ss, 1)))
        if g < len(required):
            continue
        pat = (0,) * g + tuple(1 if k > 0 else -r for ch in ss for _, k, r in ch)
        for t in combinations_with_replacement(TRIPLES, g):
            if any(all(c in w for w in t) for c in required):
                continue
            ws = t + side
            allowed = []
            for f in actions:
                new = tuple(''.join(sorted(str(f[int(c)]) for c in w)) for w in ws)
                v = tuple(sorted(new[:g]))
                if v < t:
                    break
                if v == t:
                    allowed.append((f, tuple(zip(new, pat))))
            else:
                yield p, s, ws, (0,) * g + ns, tuple(zip(ws, pat)), allowed


def maps(tags, keep, ws, ns):
    # At four sides there can be two distinct twice-used normals of one sign.
    def same(i, j):
        return ns[i] < 0 and ns[i] == ns[j] and ws[i] == ws[j]

    pairs = [(i, j) for i, j in combinations(range(len(ws)), 2) if same(i, j)]
    for f, tr in keep:
        assert sorted(tags) == sorted(tr)
        groups = [(tuple(j for j, x in enumerate(tr) if x == key),
                   tuple(j for j, x in enumerate(tags) if x == key))
                  for key in sorted(set(tags))]
        for a in product(*(permutations(dst) for _, dst in groups)):
            tau = [0] * len(ws)
            for (src, _), dst in zip(groups, a):
                for i, j in zip(src, dst):
                    tau[i] = j
            if all(same(tau[i], tau[j]) for i, j in pairs):
                yield f, tuple(tau)


def emit(key, file):
    q, rows = ((1, 1, 0), 10) if key == 'cycles' else (tuple(map(int, key)), 9)
    assert rows == 10 or len(q) == 3 and tuple(sorted(q)) == q and max(q) <= 2
    for p, s, ws, ns, tags, keep in records(q, rows):
        images = list(maps(tags, keep, ws, ns))
        assert (IDENTITY, tuple(range(rows))) in images
        print(*s, p, *ws, *ns, len(images), file=file)
        for a, b in images:
            print(*a, *b, file=file)


def build(work):
    sys.path.insert(0, str(HERE.parent/'eight-off'))
    import run
    work.mkdir(parents=True, exist_ok=True)
    for name in ('flat', 'cycles', 'second', 'adjacent'):
        flags = [] if name == 'flat' else ['-D' + name.upper()]
        subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                        *flags, HERE/'flat.cpp', '-o', work/name], check=True)
    run.seven.source = run.source
    run.seven.build(work, 13)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    if sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve())
    else:
        emit(sys.argv[1], sys.stdout)
