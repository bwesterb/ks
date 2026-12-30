"""Exact local existence and colouring certificates for 053d."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from coplanar import type_counts

SCALE = 10**12
N = 24
I = range(N)
AXES = (0,1,17)
FREE = [i for i in I if i not in AXES]
MARKED = range(17,23)


def inverse_bound(J):
    n = len(J)
    assert all(len(row)==n for row in J)
    aug = [list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(J)]
    for i in range(n):
        k = next(k for k in range(i,n) if aug[k][i])
        aug[i],aug[k] = aug[k],aug[i]
        val = aug[i][i]
        aug[i] = [x/val for x in aug[i]]
        for k in range(n):
            if k!=i and aug[k][i]:
                val = aug[k][i]
                aug[k] = [x-val*y for x,y in zip(aug[k],aug[i])]
    # The input matrix is SCALE times the true Jacobian.
    return SCALE*max(sum(map(abs,row[n:])) for row in aug)


def verify(g,x):
    assert len(g)==len(x)==N and all(len(v)==3 for v in x)
    for k,i in enumerate(AXES):
        assert x[i]==[SCALE*int(k==j) for j in range(3)]
    assert max(abs(z) for v in x for z in v)<=SCALE
    adj = [{j for j in I if g[i]>>j&1} for i in I]
    assert adj[23]==set(MARKED)
    assert all(i not in adj[i] for i in I)
    J = []
    for i in I:
        for j in range(i,N):
            assert (i in adj[j])==(j in adj[i])
            product = sum(a*b for a,b in zip(x[i],x[j]))
            if i!=j and j not in adj[i]:
                assert 10**6*abs(product)>SCALE**2
                assert 10**6*abs(product)<(10**6-1)*SCALE**2
                continue
            assert 10**11*abs(product-(i==j)*SCALE**2)<SCALE**2
            if i in FREE or j in FREE:
                J.append([(j==k)*x[i][l]+(i==k)*x[j][l] for k in FREE for l in range(3)])
    assert len(J)==63 and inverse_bound(J)<200
    counts = type_counts([v-{23} for v in adj[:23]],list(MARKED))
    w = tuple(sum(word.count('1')==i for word in counts) for i in range(7))
    assert w[:2]==(0,6)
    for i,j in combinations(range(6),2):
        assert len({(word[i],word[j]) for word in counts})==4
    print(w,len(counts),sum(counts.values()))
    return w


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    lines = iter(Path(__file__).with_suffix('.txt').read_text().splitlines())
    weights = set()
    for _ in range(8):
        g = list(map(int,next(lines).split()))
        x = [list(map(int,next(lines).split())) for i in I]
        weights.add(verify(g,x))
    assert next(lines,None) is None and len(weights)==8
