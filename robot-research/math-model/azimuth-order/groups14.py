"""101zo. Enumerate group templates for the C++ fourteen-base search."""
from itertools import combinations_with_replacement
import sys

from external_frames import R, intersection_graphs
from fourteen_frames import (DIFF, P, SLACK, U, UNPAIRED, raw_groups,
                             relabel)


def templates(n, p):
    # At p = 0 only the four ordinary groups U are possible.
    slack = n-27 if p else 0
    for extra in range(slack+1):
        for ex in combinations_with_replacement(range(2, 16), extra):
            if sum(SLACK[i] for i in ex) > slack:
                continue
            a = 34-n-p+sum(DIFF[i] for i in ex)
            if a < 0:
                continue
            for q in range(5):
                kinds = [U]*a + [P]*q + list(ex)
                cost = sum(1 if k in UNPAIRED and k != U else 2 for k in kinds)
                if cost > 8:
                    continue
                labels = len(kinds)+sum(k not in UNPAIRED for k in kinds)
                if 3 <= labels <= n-19:
                    yield kinds


def generate(n, pmin=0, pmax=6, graph=None):
    assert 0 <= pmin <= pmax <= 6
    assert graph is None or pmin == pmax
    emitted = False
    for p in range(pmin, pmax+1):
        if p == 0 and n < 30:
            continue
        shapes = list(templates(n, p))
        used = sorted(set(k for row in shapes for k in row))
        for num, (edges, adj, aut) in enumerate(intersection_graphs(p)):
            if graph is not None and graph != num:
                continue
            emitted = True
            perms = [z for z in aut if z != R]
            rows = sorted(row for k in used for row in raw_groups(k, edges, adj))
            idx = {row: i for i, row in enumerate(rows)}
            print(n, p, len(shapes), len(perms), len(rows))
            for x, y in edges:
                print(x, y)
            for shape in shapes:
                print(len(shape), *shape)
            for row in rows:
                print(*row)
            for z in perms:
                print(*(idx[relabel(row, z)] for row in rows))
    assert emitted


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert int(sys.argv[1]) in (27, 28, 29, 30)
    generate(*map(int, sys.argv[1:]))
