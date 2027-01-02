"""107zd. Project independent choices to finish all bases at the second ray."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

import six_obstruction as six

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'matching-cuts'))
import nine_example as golden
import nine_small


def pentagon(index):
    """Same labelling as nine_small.check_rows, over Q[t] with t²+t=1."""
    if index == 3:
        V = [(-1, 0, 2), (1, 0, 0), (-1, -2, -2), (1, -1, 0),
             (1, -1, 2), (1, 0, 1), (2, 1, 1), (0, 1, 1),
             (2, -2, 1), (0, 0, 1), (-2, 0, 1), (-1, -1, 1),
             (0, -1, 1), (-1, -1, 0), (0, 1, 0), (1, -1, -1)]
        return [golden.vector(*v) for v in V], golden.vector(1, 1, 1)
    assert index == 6
    order = (2, 8, 4, 9, 1, 7, 14, 11, 6, 10, 0, 5, 13, 3, 12, 15)
    V = golden.rays()
    return [V[order.index(i)] for i in range(16)], golden.metric


def cases():
    lines = (ROOT/'fields/critical_sixteen.txt').read_text().splitlines()
    for index in (3, 6):
        V, metric = pentagon(index)

        def normal(a, b):
            return golden.cross(golden.product(metric, a), golden.product(metric, b))

        def dot(a, b):
            r, s, q = golden.product(golden.product(metric, a), b)
            return golden.add(r, golden.add(s, q))

        A = list(map(int, lines[index].split()[1:]))
        for P, S, _ in nine_small.explore(A):
            assert len(S) == 1
            nine_small.verify_completion(V.copy(), metric, P, A)
            yield index, V, P, S[0], normal, dot
    yield 18, six.support(), [(1,2), (3,4), (5,6)], 0, six.cross, six.dot


def selections(adj, bases, fixed):
    if not bases:
        yield fixed
        return
    for i in bases[0]:
        if not adj[i] & fixed:
            yield from selections(adj, [b for b in bases if i not in b], fixed | {i})


def check(inputs, *, require_all=True):
    stats = Counter()
    z = golden.Z
    assert z == six.Z
    for index, V, P, s, N, dot in inputs:
        n = len(V)
        assert len(P) == 3
        U = V + [N(V[i], V[j]) for i,j in P]
        for k in range(n, n+3):
            i, j = sorted(set(range(n, n+3))-{k})
            x = N(U[i], U[j])
            assert dot(x, U[k]) != z
            p = N(U[s], x)
            q = N(U[s], p)
            y = N(q, U[k])
            D = U + [p, q, x, y]
            assert all(v != (z,z,z) for v in D)
            a, b = n+5, n+6
            # A coincidence of two marks would itself be allowed.
            same = [(i,j) for i,j in combinations(range(len(D)), 2)
                    if N(D[i], D[j]) == (z,z,z)]
            if same:
                assert any(i < n or j >= a for i,j in same)
                stats[index, 'bad'] += 1
                continue
            adj = [set() for _ in D]
            for i,j in combinations(range(len(D)), 2):
                if dot(D[i], D[j]) == z:
                    adj[i].add(j)
                    adj[j].add(i)
            assert adj[a] | adj[b] == set(range(n, n+5))
            bases = [(i,j,k) for i,j,k in combinations(range(len(D)), 3)
                     if j in adj[i] and k in adj[i] & adj[j]]
            assert len(bases) == 9
            assert set.union(*map(set, bases)) == set(range(n+5))
            stats[index, 'valid'] += 1
            for key, fixed, pole in [('x', a, b), ('y', b, a)]:
                count = 0
                for S in selections(adj, bases, {fixed}):
                    assert all(len(S.intersection(B)) == 1 for B in bases)
                    assert all(S.isdisjoint(adj[i]) for i in S)
                    rays = [N(D[pole], D[i]) for i in S]
                    if not all(dot(u, v) != z for u,v in combinations(rays, 2)):
                        assert not require_all
                        stats[index, 'miss-'+key] += 1
                        continue
                    count += 1
                assert count > 0
                stats[index, key] += count
    return stats


if __name__ == '__main__':
    stats = check(cases())
    for index in (3, 6, 18):
        print(index, *(stats[index, k] for k in ('bad', 'valid', 'x', 'y')))
