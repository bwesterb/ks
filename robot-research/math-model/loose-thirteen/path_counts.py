"""Tally candidate extra pairs in the 29 path and cycle diagrams."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path


def cases():
    path = Path(__file__).resolve().parents[1]/'flat-data'/'flat13.txt'
    for i, line in enumerate(path.read_text().splitlines(), 1):
        bases = [set(map(int, q.split(','))) for q in line.split() if ',' in q]
        assert len(bases) == 13
        d = [{j for j, b in enumerate(bases) if a & b and j != k}
             for k, a in enumerate(bases)]
        if max(map(len, d)) > 2 or d.count(set()) > 2:
            continue
        edges = [(v, w) for v, ns in enumerate(d) for w in ns if v < w]
        assert len(edges) == 10
        # The line graph records mate pairs of ordinary rays.
        h = {e: {f for f in edges if e != f and set(e) & set(f)} for e in edges}
        c = Counter()
        for a, b in combinations(edges, 2):
            if b in h[a] or h[a] & h[b] or any(h[t] & h[b] for t in h[a]):
                continue
            c[tuple(sorted([len(h[a]), len(h[b])]))] += 1
        yield i, d, h, c


if __name__ == '__main__':
    rows = list(cases())
    assert len(rows) == 29
    for a, b in combinations_with_replacement(range(3), 2):
        counts = [c[a, b] for i, d, h, c in rows]
        print(a, b, sum(counts), sum(bool(k) for k in counts))
