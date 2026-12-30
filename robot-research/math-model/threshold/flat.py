"""Arithmetic checks for 045c and comparison with 029b, standard Python 3."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy
from check import N, S, h0, make_h, sqrt


def check_costs():
    assert 10**7*h0.hi <= 2*446582*S
    assert 10**7*(h0/2-make_h()[N]).hi <= 122963*S
    assert 10**7*((3*sqrt(2)-4)/16*8/25).hi <= 48530*S
    assert 17*79420 <= 25*54006
    assert 2*(17*155524+8*122963) <= 25*290210
    assert 17*155524+8*446582 <= 25*(145450+103213)
    assert 14291*10 == 145450-2540
    assert 311048*34-3*(311048-79420) < 10**7
    assert 311048*33-2*(311048-79420) < 10**7
    d = 290900-103213-54006
    assert 290900*34-d+5*48530 < 10**7
    assert 290900*35-2*d < 10**7


def odds(g):
    """Simple odd cycles of a connected graph of bases."""
    def visit(path):
        start, last = path[0], path[-1]
        for x in range(start, len(g)):
            if not (g[last] >> x & 1):
                continue
            if x == start:
                if len(path) >= 5 and len(path) % 2 and path[1] < last:
                    yield tuple(path)
            elif x not in path:
                yield from visit(path+[x])
    for i in range(len(g)):
        yield from visit([i])


@lru_cache(None)
def component(g):
    q = [x.bit_count() for x in g]
    W = sum(x*(x-1)//2 for x in q)
    L = sum(3-max(q[i], q[j]) for i, row in enumerate(g)
            for j in range(i) if row >> j & 1)
    o = sum(1 for _ in odds(g))
    return W, L, o


def ceildiv(x, y):
    return -((-x)//y)


@lru_cache(None)
def cut(W, L, p, o, M):
    """Lower bounds on E at a fixed M. Apply both affine pieces at P=0
    and P=2E-M-2p. The larger of those two bounds is necessary."""
    s = min(M, L)
    w = 10**7-311048*W-79420*s
    a = 10**7-290210*W-103213*M-54006*s-48530*o
    win = max(ceildiv(w, 311048), ceildiv(w-129284*(M+2*p), 52480))
    mix = max(ceildiv(a, 290900), ceildiv(a-2540*(M+2*p), 285820))
    return win, mix


def census(graphs, n, T):
    count = Counter()
    before = after = 0
    higher = [0]*3
    w = 3*T-n
    for parts in graphs(T, w):
        W, L, o = map(sum, zip(*(component(g) for g in parts)))
        p = n-w
        old = ceildiv(10**7-311048*W-79420*L, 311048)
        m0 = 1 if o else 2
        # The first 51 values suffice to witness equality for E and
        # bound the minimum N. At any larger M, N >= M > 50.
        rows = [cut(W, L, p, o, m) for m in range(51)]
        assert min(max(k) for k in rows[m0:]) == old
        win = min(rows[m][0]+m+W for m in range(m0, 51))
        joint = min(max(rows[m])+m+W for m in range(m0, 51))
        lower = max(35 if o else 36, joint)
        assert lower <= 50
        count[lower] += 1
        before += joint > win
        after += lower > win
        for i, m in enumerate((2, 4, 6)):
            higher[i] += rows[m][1] > old
    print(n, T, 'patterns', sum(count.values()), 'higher E at M=2,4,6', higher,
          'higher N', before, after, 'distribution', sorted(count.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_costs()
    generate = runpy.run_path(str(Path(__file__).resolve().parents[1]
                                  / 'flat-data/check.py'))['graphs']
    for T in (11, 12, 13, 14):
        for n in (29, 30):
            census(generate, n, T)
