"""Verify the finite steps of 034f with the Python standard library."""
from functools import cache
from itertools import product

from check_six import (A, C, EDGES, G, S, UNITS, bits, children, cos,
                       edges, interval, pi, sqrt)

F = EDGES + [24, 27, 30]
THRESHOLD = [0]*9 + [12,14,16,19,22,25,28]
COUNTS = [1,1,2,4,8,18,44,117,351,84,258,1128,1098,957,843,876]
# Lower bounds on (internal triangles, internal triangles + additional
# bases needed to cover the vertices lying on none of them).
BOUNDS = {(4,4):(1,1), (5,6):(2,2), (12,21):(4,6), (13,23):(3,6),
          (13,24):(4,7), (14,25):(2,6), (14,26):(5,7), (14,27):(6,8),
          (15,28):(4,6), (15,29):(6,7), (15,30):(8,8)}


def additional(g, unknown):
    """Uncovered vertices minus their maximum matching size."""
    if not unknown:
        return 0
    i = next(bits(unknown))
    rest = unknown ^ (1 << i)
    return 1 + min([additional(g, rest)] +
                   [additional(g, rest ^ (1 << j)) for j in bits(g[i] & rest)])


def matchings(extra, unused, need, chosen, budget):
    """Endpoint masks of all matchings that cover need, including repetitions."""
    if budget < 0 or budget < need.bit_count():
        return
    if not unused:
        if not need:
            yield chosen
        return
    i = next(bits(unused))
    rest = unused ^ (1 << i)
    if not (need >> i & 1):
        yield from matchings(extra, rest, need, chosen, budget)
    for j in bits(extra[i] & rest):
        pair = (1 << i) | (1 << j)
        yield from matchings(extra, rest ^ (1 << j), need & ~pair,
                             chosen | pair, budget-2)


def verify_graphs():
    graphs = {()}
    high14, high15 = [], []
    for n in range(1,16):
        m = THRESHOLD[n]
        assert THRESHOLD[n-1] <= m - 2*m//n
        graphs = {h for g in graphs for h in children(g,m)}
        assert len(graphs) == COUNTS[n] and max(map(edges,graphs)) == F[n]
        print(n, 'vertices, at least', m, 'edges, graphs', len(graphs), 'max', F[n])
        for g in graphs:
            e = edges(g)
            if (n,e) not in BOUNDS:
                continue
            extra = tuple(sum(1 << j for j in bits(g[i]) if not g[i] & g[j])
                          for i in range(n))
            deg = [(g[i]^extra[i]).bit_count() for i in range(n)]
            assert all(d % 2 == 0 for d in deg) and sum(deg) % 6 == 0
            a = sum(deg)//6
            uncovered = sum(1 << i for i,d in enumerate(deg) if not d)
            c = a + additional(g, uncovered)
            amin, cmin = BOUNDS[n,e]
            assert a >= amin and c >= cmin
            # With one earlier contact per vertex, each private vertex
            # contributes max(0, internal degree - 3) to the surplus.
            weight = [max(0,u.bit_count()-3) for u in g]
            if (n,e) == (14,25):
                for M in matchings(extra, (1 << 14)-1, uncovered, 0, 17-3*a):
                    k = [d//2 + (M >> i & 1) for i,d in enumerate(deg)]
                    assert min(k) >= 1 and sum(k) <= 17
                    high14.append(sum(weight[i] for i,v in enumerate(k) if v == 1))
            if (n,e) == (15,28) and c <= 6:
                assert a == 6 and not uncovered
                high15.append(sum(weight[i] for i,d in enumerate(deg) if d == 2)-2)
    assert (len(high14), min(high14)) == (208,3)
    assert (len(high15), min(high15)) == (8,5)
    for d, vals in [(14,high14),(15,high15)]:
        print(d, 'special block cases', len(vals), 'minimum surplus', min(vals))


@cache
def options(d, t, first, terminal, larger, omit):
    """Rows for a block, with score e + g minus its contribution to r."""
    if terminal and (first or d == 4):
        return ()
    if d == 3 and t != 1:
        return ()
    result = {}
    for e in range(d-1,F[d]+1):
        if first:
            g = max(i for i in range(d)
                    if (i < d-1 or e <= i)
                    and e <= F[d-i] + i + i//2 + (d-i)*(d-i-1)//2)
        elif terminal:
            g = d
            if not larger and 2*e > 3*d:
                continue
            if omit and (d,e) == (14,25):
                continue
        else:
            g = d-1
            if not larger and 2*e > 3*(d-1)+8:
                g -= 1
        if omit and (d,e) == (15,28):
            g = min(g,12)
        amin, cmin = BOUNDS.get((d,e), (0,0))
        for a in range(amin,min(t,e//3)+1):
            b = t-a
            if 2*b > g:
                continue
            new = max(0,d-3*a-2*b,cmin-t)
            if terminal and new:
                continue
            score = e + g - int(terminal and d == 3)
            result[b,new] = max(score,result.get((b,new),-1))
    return tuple((b,u,v) for (b,u),v in result.items())


@cache
def best(n, t, blocks, pending, last, larger, omit):
    if blocks == 0:
        return 0 if n == t == pending == 0 else -1000
    value = -1000
    for d in range(3,n-3*(blocks-1)+1):
        for terminal in (False,True):
            if last and not terminal:
                continue
            for h in range(t+1):
                for b,new,score in options(d,h,blocks==5,terminal,larger,omit):
                    debt = max(0,pending-b)+new
                    if debt > t-h:
                        continue
                    later = larger or (d > 3 and not terminal)
                    value = max(value, score + best(n-d,t-h,blocks-1,debt,
                                                    terminal,later,omit))
    return value


def verify_bounds():
    for n, omit, bound in [(29,False,60), (30,False,63), (30,True,62)]:
        upper = 3 + best(n-3,10,5,0,False,False,omit)
        assert upper == bound
        print(n, 'omit special blocks', omit, 'M-r at most', upper)
    z = interval(1)/2
    u = cos(pi*z/4)
    slope = (G(1,2)-z*u/sqrt(1+u*u))/2
    assert 169*A*S < 1000*slope.lo*UNITS
    assert 1000*slope.hi*UNITS < 310*A*S
    assert 1000*26240 < 169*A
    for r,j in product(range(5), (0,1)):
        h = 3*j
        linear = (1000*(62+2*r+2*j)-831*h)*A + 8000*C
        tangent = (1000*(66-3*r)+169*h+310*max(0,5*r+2*j-2-h))*A
        assert min(linear,tangent) < 1000*UNITS
    print('All bounds verified.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify_graphs()
    verify_bounds()
