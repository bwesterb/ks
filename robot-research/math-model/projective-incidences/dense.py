"""Small upper bounds for the number of real perpendicular pairs (104f)."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'skeleton-general'))
from check_six import EDGES, bits, children, edges


FLAG = (
    (1,1,0), (1,-1,0), (0,0,1), (1,0,0), (0,1,0),
    (1,1,-1), (1,0,1), (1,0,-1), (1,-1,1), (0,1,1),
    (1,1,1), (0,1,-1), (1,-1,-1),
    (2,-1,1), (1,-1,-3), (1,-2,1), (2,1,0), (1,-2,-1)
)
NEXT = (
    (0,0,1), (0,1,-1), (0,1,0), (0,2,1), (1,-2,-2),
    (1,-2,1), (1,-1,0), (1,0,-1), (1,0,0), (1,0,2),
    (1,1,-2), (1,1,1), (1,2,0), (2,-4,-1), (2,-1,-1),
    (2,-1,2), (2,0,1), (2,1,0), (2,2,-1),
    (1,-2,4), (4,1,-2), (2,-1,-4), (5,2,2), (4,4,1),
    (2,-3,-2), (4,-2,7)
)


def check_example(rows):
    assert all(any(v) for v in rows)
    costs = [0]
    for j, v in enumerate(rows):
        extra = 0
        for w in rows[:j]:
            assert any(v[i]*w[k] != v[k]*w[i] for i,k in combinations(range(3),2))
            extra += sum(a*b for a,b in zip(w,v)) == 0
        costs.append(costs[-1]+extra)
    return costs


def small():
    # A vertex of minimum degree in a graph with m edges on n vertices
    # has degree at most floor(2m/n). Thus the retained thresholds are safe.
    thresholds = [0]*10 + [13, 15, 18]
    by_size = [{()}]
    for n in range(1, 13):
        b = thresholds[n]
        assert b - (2*b)//n >= thresholds[n-1]
        gs = {h for g in by_size[-1] for h in children(g, b)}
        assert max(map(edges, gs)) == EDGES[n]
        print('small', n, b, len(gs), EDGES[n])
        by_size.append(gs)
    return by_size


def signs(g):
    """Can the oriented two-edge paths have consistent determinant signs?"""
    # Bit zero is the constant term. The order of each pair is fixed.
    var = {}
    for mask in g:
        for i, j in combinations(bits(mask), 2):
            assert (i, j) not in var
            w = 1 << (1 + len(var)//2)
            var[i, j], var[j, i] = w, w ^ 1
    old = {}
    pivots = {}
    for i, m in enumerate(g):
        for j in bits(m & ((1 << i)-1)):
            for u in bits(g[i] ^ (1 << j)):
                for v in bits(g[j] ^ (1 << i)):
                    line = var[u, j] ^ var[i, v]
                    if u != v:
                        line ^= old.setdefault((min(u,v), max(u,v)), line)
                    while line:
                        a = line.bit_length()-1
                        if not a:
                            return False
                        if a not in pivots:
                            pivots[a] = line
                            break
                        line ^= pivots[a]
    return True


def stars(g, d, a, b, low):
    """Place d neighbours of a pole. Pair off the first 2a of them."""
    r = len(g)
    deg = [x.bit_count() for x in g]
    required = sum(1 << i for i in range(r) if deg[i] == low-1)
    if required.bit_count() > b or r-deg.count(d) < b:
        return
    lo = [low-1-(i < 2*a) for i in range(d)]
    hi = [d-1-(i < 2*a) for i in range(d)]
    group = [0]*d
    # Vertices of g sharing a neighbour cannot go into the same group.
    near = [sum(1 << j for j in range(r) if g[i] & g[j]) for i in range(r)]
    order = sorted(range(r), key=lambda v: (deg[v], -near[v].bit_count()))

    def visit(i, left, paired, free):
        if i == r:
            if left or any(q.bit_count() < t for q, t in zip(group,lo)):
                return
            h = list(g) + [1 << (r+d)]*d + [((1 << d)-1) << r]
            for j, mask in enumerate(group):
                h[r+j] |= mask
                for v in bits(mask):
                    h[v] |= 1 << (r+j)
                if j < 2*a:
                    h[r+j] |= 1 << (r+(j ^ 1))
            yield tuple(h)
            return
        if left > r-i or sum(max(0, t-q.bit_count()) for q,t in zip(group,lo)) > left:
            return
        v = order[i]
        if not required >> v & 1:
            yield from visit(i+1, left, paired, free)
        if left == 0 or deg[v] == d:
            return
        for j in range(d):
            if group[j].bit_count() >= hi[j] or group[j] & near[v]:
                continue
            if j < 2*a:
                # Any unopened pair can be the next pair. Its two positions
                # are interchangeable until one has been used.
                if j//2 > paired or (j % 2 and not group[j-1]):
                    continue
                if g[v] & group[j ^ 1]:
                    continue
            elif j > free:
                continue
            group[j] |= 1 << v
            if j < 2*a:
                yield from visit(i+1, left-1, max(paired, j//2+1), free)
            else:
                yield from visit(i+1, left-1, paired, max(free, j+1))
            group[j] ^= 1 << v
    yield from visit(0, b, 0, 2*a)


def verify():
    if not __debug__:
        raise SystemExit('Run with assertions')
    small_graphs = small()
    bounds = list(EDGES)
    # A subgraph with exactly one edge above each claimed bound would
    # have the stated minimum degree by deleting a vertex of least degree.
    for n, bound in enumerate([24,26,28,31,33,36], 13):
        m = bound+1
        low = m-bounds[-1]
        assert low >= 3
        total = 0
        # The neighbours of any vertex have disjoint sets of other
        # neighbours. Use the resulting upper bound on the maximum degree.
        for d in range((2*m+n-1)//n, (n-1)//(low-1)+1):
            delta = d if 2*m == n*d else low
            r = n-d-1
            if delta*(n-1)+d > 2*m:
                continue
            floor = max(m-(n-1)-d//2, (r*(delta-1)+1)//2)
            assert floor >= (0 if r < 10 else [13,15,18][r-10])
            if floor > bounds[r]:
                continue
            count = 0
            for g in small_graphs[r]:
                if any(not delta-1 <= q.bit_count() <= d for q in g):
                    continue
                for a in range(d//2+1):
                    b = m-d-a-edges(g)
                    if not d*(delta-1)-2*a <= b <= min(r, d*(d-1)-2*a):
                        continue
                    for h in stars(g, d, a, b, delta):
                        assert edges(h) == m and max(map(int.bit_count,h)) == d
                        assert min(map(int.bit_count,h)) >= delta
                        assert not signs(h), (n, h)
                        count += 1
            print('rooted', n, m, d, count)
            total += count
        print('total', n, m, total)
        assert total == [0,3,151,3,7334,184][n-13]
        bounds.append(bound)
    assert check_example(FLAG) == bounds
    assert check_example(NEXT)[19:] == [3*n-18 for n in range(19,27)]
    return bounds


if __name__ == '__main__':
    print(verify())
