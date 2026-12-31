"""049j. Graph tests for a generating pair of half angles, over the integers."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'math-model/review'))
from matching import read_graph


def pair(i, j):
    return (i, j) if i < j else (j, i)


def triangles(g):
    return [(i, j, k) for i in g for j in g[i] if j > i
            for k in g[i] & g[j] if k > j]


def reflections(g):
    """Three horizontal witnesses for a pair of triples at a pole."""
    triples = triangles(g)
    half = set()
    for v in g:
        table = {}
        for t in triples:
            if v in t or g[v].intersection(t) or any(not g[v] & g[x] for x in t):
                continue
            axis = {next(iter(g[v] & g[x])): x for x in t}
            assert len(axis) == 3
            key = tuple(sorted(axis))
            if key in table:
                other = table[key]
                for h in key:
                    i, j = axis[h], other[h]
                    if j in g[i]:
                        half.update((pair(v, i), pair(v, j)))
            else:
                table[key] = axis
    return half


def log_halves(g):
    """Eliminate variables by exact sparse row operations."""
    x = {}  # One expression for -log c on each three-edge endpoint pair.
    pivots = {}

    def add(a, i, v):
        a[i] = a.get(i, 0) + v
        if not a[i]:
            del a[i]

    def reduce_row(a):
        while a:
            i = max(a)
            if i not in pivots:
                break
            b = pivots[i]
            d = gcd(a[i], b[i])
            u, v = b[i] // d, a[i] // d
            if u != 1:
                for j in a:
                    a[j] *= u
            for j, w in b.items():
                add(a, j, -v*w)

    for s, t in combinations(sorted(g), 2):
        if t in g[s]:
            continue
        for a in g[s]:
            for b in g[t] & g[a]:
                # s,a,b,t must be a simple path as s,t are distinct nonedges.
                row = {}
                if b not in g[s]:
                    add(row, pair(s, b), 1)
                if a not in g[t]:
                    add(row, pair(a, t), 1)
                p = (s, t)
                if p not in x:
                    x[p] = row
                    continue
                for j, w in x[p].items():
                    add(row, j, -w)
                reduce_row(row)
                if row:
                    i = max(row)
                    d = gcd(*row.values()) * (1 if row[i] > 0 else -1)
                    pivots[i] = {j: v // d for j, v in row.items()}

    half = set()
    for p, r in x.items():
        if g[p[0]] & g[p[1]]:
            row = r.copy()
            add(row, p, -1)
            reduce_row(row)
            if not row:
                half.add(p)
    return half



def starts(g, half):
    for a in g:
        for b in sorted(g[a]):
            if b <= a:
                continue
            for i in sorted(g[a] - g[b] - {b}):
                if pair(i, b) not in half:
                    continue
                for j in sorted(g[b] - g[a] - {a}):
                    if pair(j, a) in half:
                        yield a, b, i, j


def full(g, start):
    known = set(start)
    while True:
        before = len(known)
        for v in g:
            if v not in known and len(g[v] & known) >= 2:
                known.add(v)
        if len(known) == before:
            return len(known) == len(g)


def cross(u, v):
    return tuple(u[i-2]*v[i-1] - v[i-2]*u[i-1] for i in range(3))


def primitive(x):
    first = next(u for u in x if u)
    d = gcd(*x) * (1 if first > 0 else -1)
    return tuple(u // d for u in x)


def reconstruct(g, start):
    s = dict(zip(start, [(1, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 1)]))
    while True:
        before = len(s)
        for v in g:
            old = g[v] & s.keys()
            if v not in s and len(old) >= 2:
                i, j = sorted(old)[:2]
                s[v] = primitive(cross(s[i], s[j]))
        if len(s) == before:
            break
    assert len(set(s.values())) == len(s)
    for i, j in combinations(sorted(s), 2):
        zero = sum(a*b for a, b in zip(s[i], s[j])) == 0
        assert zero == (j in g[i])
    return s


def record(line):
    g = dict(enumerate(read_graph(line)))
    assert all(len(u & v) <= 1 for u, v in combinations(g.values(), 2))
    return g


def controls(path, detailed=False):
    counts = Counter()
    for i, line in enumerate(path.read_text().splitlines()):
        g = record(line)
        s = list(starts(g, reflections(g)))
        a = next((p for p in s if full(g, p)), None)
        source = 'reflection'
        if a is None:
            a = next((p for p in starts(g, log_halves(g)) if full(g, p)), None)
            source = 'products' if a else 'undecided'
        if a:
            assert len(reconstruct(g, a)) == len(g)
        elif detailed:
            print('input', i+1, 'largest reflection start',
                  max((len(reconstruct(g, p)) for p in s), default=0))
        counts[len(g), source] += 1
    print(path.name)
    print(sorted(counts.items()))
    print('totals', {k: sum(c for (n, t), c in counts.items() if t == k)
                     for k in ('reflection', 'products', 'undecided')})
    return counts


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('files', nargs='*', type=Path)
    args = parser.parse_args()
    counts = controls(ROOT/'experiments/interval-test/real.g6', True)
    assert sum(c for (_, k), c in counts.items() if k == 'reflection') == 49
    assert counts[33, 'undecided'] == 1
    for f in args.files:
        controls(f)
