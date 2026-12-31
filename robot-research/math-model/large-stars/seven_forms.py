"""057zj. Seven bases missing a frame. Generate incidence before octants."""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

import subprocess
import sys
import tempfile

NBASES = range(7)
AXES = (1, 2, 3)
WORDS = ('012', '013', '023', '123')
SIDES = (None, ('01', '23'), ('02', '13'), ('03', '12'))


def cells(shape):
    """Refine the seven bases by their incidences with shared rays."""
    labels = (0,)*7
    while True:
        signs = [(labels[i], tuple(sorted(tuple(sorted(labels[j] for j in v))
                                          for v in shape if i in v)))
                 for i in NBASES]
        order = sorted(set(signs))
        new = tuple(order.index(x) for x in signs)
        if new == labels:
            return [[i for i in NBASES if labels[i] == x] for x in sorted(set(labels))]
        labels = new


def canonical(shape):
    best = None
    for blocks in product(*(permutations(c) for c in cells(shape))):
        old = sum(blocks, ())
        f = tuple(old.index(i) for i in NBASES)
        sig = tuple(sorted(tuple(sorted(f[i] for i in v)) for v in shape))
        if best is None or sig < best:
            best = sig
    return best


@lru_cache(None)
def automorphisms(shape):
    # Include the induced permutation of shared rays.
    parts = cells(shape)
    result = []
    for blocks in product(*(permutations(c) for c in parts)):
        f = [0]*7
        for c, b in zip(parts, blocks):
            for i, j in zip(c, b):
                f[i] = j
        arcs = [tuple(sorted(f[i] for i in v)) for v in shape]
        if tuple(sorted(arcs)) == shape:
            result.append((tuple(f), tuple(shape.index(v) for v in arcs)))
    return result


def extend(shape, capacity):
    deg = [sum(i in v for v in shape) for i in NBASES]
    link = [0]*7
    for v in shape:
        for i, j in permutations(v, 2):
            link[i] |= 1 << j
    far = {(j, k) for j, k in combinations(NBASES, 2)
           if not (link[j] >> k & 1 or link[j] & link[k] or
                   any(link[a] & link[k] for a in NBASES if link[j] >> a & 1))}
    for size in range(2, min(capacity+1, 4)+1):
        for v in combinations((i for i in NBASES if deg[i] < 3), size):
            if all(pair in far for pair in combinations(v, 2)):
                yield v


@lru_cache(None)
def skeleton():
    # Weight is total repeated occurrences. Singletons fill all free slots.
    A = [set() for _ in range(7)]
    A[0].add(())
    for p in range(6):
        for shape in A[p]:
            for v in extend(shape, 6-p):
                A[p+len(v)-1].add(canonical(shape+(v,)))
    assert [len(row) for row in A] == [1, 1, 3, 7, 16, 33, 46]
    return [sorted(row) for row in A]


def maps(r):
    # Only axes of equal multiplicity may be interchanged.
    for pi in permutations(AXES):
        if tuple(r[i-1] for i in pi) == r:
            for sign in range(4):
                z = (0,)+pi
                yield z, tuple(i ^ sign for i in z)


def image(norm, f, perm):
    # A positive side of label i has interior octants 0, i.
    pi, c = perm
    row = [0]*7
    for j, x in enumerate(norm):
        if x:
            t = pi[abs(x)]
            s = c[0] in (0, t)
            row[f[j]] = t if s == (x > 0) else -t
    return tuple(row)


def marked(shape, r, S, X):
    # S gives the labels carrying sides. X gives the unpaired ones.
    deg = tuple(sum(i in a for a in shape) for i in NBASES)
    side = sorted(S)
    geom = [(pi, c) for pi, c in maps(r)
            if {pi[i] for i in S} == S and {pi[i] for i in X} == X]
    group = automorphisms(shape)
    for mark in permutations((i for i in NBASES if deg[i] < 3), len(S)):
        norm = [0]*7
        for j, i in enumerate(side):
            norm[mark[j]] = i
        key = tuple(norm)
        if any(tuple(map(abs, image(norm, f, p))) < key for f, u in group for p in geom):
            continue
        stab = [(f, u, p) for f, u in group for p in geom
                if tuple(map(abs, image(norm, f, p))) == key]
        for signs in product((-1, 1), repeat=len(side)):
            row = list(norm)
            for x, i in zip(signs, mark):
                row[i] *= x
            c = tuple(row)
            if any(image(row, f, p) < c for f, u, p in stab):
                continue
            yield c, [(f, u, p[1]) for f, u, p in stab if image(row, f, p) == c]


def colourings(shape, norm, group):
    # First colour shared rays. Then each interior triple only needs
    # a missing octant, since its remaining singleton slots are interchangeable.
    domain = [sum(1 << j for j in range(4)
                  if i == 0 or ((j in (0, abs(i))) == (i > 0))) for i in norm]
    common = 15
    for j in AXES:
        f = next((x for x, v in enumerate(norm) if abs(v) == j), None)
        common &= 15 ^ domain[f] if f is not None else 0
    pure = [i for i, x in enumerate(norm) if x == 0]
    coloured = []
    miss = [0]*7

    def missing(t, need, stab):
        if len(pure)-t < need.bit_count():
            return
        if t == len(pure):
            key = tuple(miss[i] for i in pure)
            if not any(tuple(c[miss[f[i]]] for i in pure) < key for f, c in stab):
                yield tuple(coloured), tuple(miss)
            return
        i = pure[t]
        for c in range(4):
            if domain[i] >> c & 1:
                miss[i] = c
                yield from missing(t+1, need & ~(1 << c), stab)

    def visit(t, choices):
        if t == len(shape):
            stab = [(tuple(f.index(i) for i in NBASES), c) for f, u, c in choices]
            yield from missing(0, 15 ^ common, stab)
            return
        e = shape[t]
        for k in range(4):
            if any(not (domain[i] >> k & 1) for i in e):
                continue
            for i in e:
                domain[i] ^= 1 << k
            coloured.append(k)
            kept = []
            for f, u, c in choices:
                if max(u[:t+1]) > t:
                    kept.append((f, u, c))
                    continue
                new = tuple(c[coloured[u.index(i)]] for i in range(t+1))
                if new < tuple(coloured):
                    break
                if new == tuple(coloured):
                    kept.append((f, u, c))
            else:
                yield from visit(t+1, kept)
            coloured.pop()
            for i in e:
                domain[i] |= 1 << k
    yield from visit(0, group)


def subsets(items):
    for k in range(len(items)+1):
        for v in combinations(sorted(items), k):
            yield set(v)


def groups(N, r):
    # A missing third axis is recorded with multiplicity zero.
    listed = r[2] != 0
    T = sum(r)+(5 if listed else 7)
    for S in subsets(AXES):
        if not listed and not {1, 2} <= S:
            continue
        for X in subsets(S):
            if not listed and 3 in S-X:
                continue
            key = (sorted(S), sorted(X))
            if any((sorted(pi[i] for i in S), sorted(pi[i] for i in X)) < key
                   for pi, c in maps(r)):
                continue
            m = N-(2*sum(r)+(-3 if listed else 2))-len(X)
            p = 21-len(S)-m
            if m < 15 or p < 0:
                continue
            for shape in skeleton()[p]:
                if any(len(v) > min(3 if T <= 13 else 4, T-6-max(r)) for v in shape):
                    continue
                for norm, group in marked(shape, r, S, X):
                    if any(len(v) == 4 and
                           any(all(abs(norm[i]) != j for i in v) and
                               (j in S or r[j-1] == 4) for j in AXES)
                           for v in shape):
                        continue
                    if T == 12:
                        # At X of multiplicity three, the other axis/axes
                        # account for two cuts. The remaining cut, if any,
                        # must contain each active triple ray.
                        if 1 in S and any(len(v) == 3 and
                                          all(abs(norm[i]) != 1 for i in v)
                                          for v in shape):
                            continue
                        # A non-axis horizontal has multiplicity at most two.
                        # Hence if there is no interior triple ray the number
                        # of active rays is at least 24-b by 056ar.
                        b = 2+(1 in S)
                        e = (1 in X)+(not listed)
                        if not any(len(v) == 3 for v in shape) and N-7-e < 24-b:
                            continue
                    yield S, X, shape, norm, group


def encode(N, r, X, shape, norm, A, M):
    listed = r[2] != 0
    m = N-(2*sum(r)+(-3 if listed else 2))-len(X)
    # First all the non-axis plane normals, paired in order by plane.
    names, labels, fixed = {}, [], []
    def add(i, j, sign):
        key = i, j, sign
        if key not in names:
            names[key] = m+len(labels)
            labels.append(sign*i)
        return names[key]

    axes = (1, 2, 3) if listed else (1, 2)
    first = N-len(axes)
    if listed:
        fixed.append((first, first+1, first+2))
    for i in axes:
        for j in range(r[i-1]-listed):
            fixed.append((first+i-1, add(i, j, -1), add(i, j, 1)))
    colour = list(A)
    for i, h in enumerate(norm):
        d = {A[t]: t for t, v in enumerate(shape) if i in v}
        word = SIDES[abs(h)][h < 0] if h else WORDS[3-M[i]]
        b = []
        for digit in map(int, word):
            if digit not in d:
                d[digit] = len(colour)
                colour.append(digit)
            b.append(d[digit])
        if h:
            b.append(add(abs(h), -1 if abs(h) in X else 0, 1 if h > 0 else -1))
        fixed.append(tuple(b))
    assert m == len(colour) == first-len(labels)
    assert len(fixed) == sum(r)+(5 if listed else 7)
    rec = (N, 8, m, first, ''.join(map(str, colour)), *labels, *axes, *sum(fixed, ()))
    return ' '.join(map(str, rec))+'\n'


def profiles():
    for r, sizes in [
            ((3, 2, 0), (27, 28)), ((3, 2, 2), (26, 27, 28)),
            ((3, 3, 0), (29, 30)), ((3, 3, 2), (28, 29, 30)),
            ((3, 3, 3), (30,)), ((4, 3, 2), (30,)), ((5, 2, 2), (30,))]:
        for N in sizes:
            yield ''.join(map(str, r))+str(N), (N, r)


def run(tag, N, r, work, part, total):
    from seven_contacts import build
    T = sum(r)+(5 if r[2] else 7)
    binary = work/f'run{T}'
    if not binary.exists():
        build(work, T)
    marked_count = records = 0
    with tempfile.TemporaryFile() as f:
        for i, (S, X, shape, norm, group) in enumerate(groups(N, r)):
            if i % total != part:
                continue
            marked_count += 1
            for A, M in colourings(shape, norm, group):
                f.write(encode(N, r, X, shape, norm, A, M).encode('ascii'))
                records += 1
        print(tag, 'part', part, 'of', total, 'marked', marked_count, 'frames', records, flush=True)
        f.seek(0)
        subprocess.run([binary], stdin=f, check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    choices = dict(profiles())
    part, total = 0, 1
    args = sys.argv[1:]
    if args and args[0] == '--part':
        part, total = map(int, args[1:3])
        args = args[3:]
        assert 0 <= part < total
    with tempfile.TemporaryDirectory() as t:
        for tag in args or choices:
            N, r = choices[tag]
            run(tag, N, r, Path(t), part, total)


if __name__ == '__main__':
    main()
