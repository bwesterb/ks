"""Directed constants, local charges and the 029b census. Standard Python 3."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import runpy
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, pi

A, C, UNIT = 155524, 39710, 10**7


def G(i,j):
    return 2*f(pi*i/(2*j))


def upper(v):
    return (v.hi*UNIT + S-1)//S


def check_costs():
    a = G(1,2)-G(1,1)/2
    b = (3*G(2,3)-2*G(1,1))/2
    joint = (4*G(1,2)+3*G(2,3)-4*G(1,1))/2
    assert upper(a) <= A
    assert upper(b) <= A+2*C
    assert upper(joint) <= 3*A+2*C
    u = [upper(((4+k)*G(4,4+k)-4*G(1,1))/2) for k in range(5)]
    u[0] = 0
    assert u[4] <= 4*A
    for z1,z2 in combinations_with_replacement(range(3),2):
        z = z1+z2
        for m in range(5-z):
            k = m+z
            cost = min(u[k], z*A + (upper(b) if m == 1 else u[m]))
            if z2 == 2:
                cost = min(cost,k*A)
            if z == 1 and m == 2:
                cost = min(cost,upper(joint))
            assert cost <= k*A + 2*C*(2-z2)
    print('private, one blocker, three with mate',upper(a),upper(b),upper(joint))


def test_arcs(n):
    """Finite stress test. The proof for continuous angles is in the note."""
    circle = (1 << (2*n))-1
    for h in range(n+1):
        def arc(j):
            m = ((1<<h)-1)<<j
            return (m | (m>>(2*n))) & circle
        for d in range(n):
            wins = ~((arc(0)|arc(n)) & (arc(d)|arc(n+d)))
            fixed = wins & arc(0)
            others = [wins & arc(i) for i in range(2*n)]
            limit = min(3*h,2*n-h,4*(n-h))
            for x,y in combinations_with_replacement(others,2):
                assert (fixed | x | y).bit_count() <= limit


def bounds(T,line):
    bases = [tuple(map(int,t.split(','))) for t in line.split()]
    incidence = Counter(x for base in bases for x in base)
    assert len(bases)==T and len(incidence)==29 and max(incidence.values())==2
    q = [sum(incidence[x]==2 for x in base) for base in bases]
    Z = [sorted(q[i]-1 for i,b in enumerate(bases) if v in b)
         for v,r in incidence.items() if r==2]
    W = sum(x*(x-1)//2 for x in q)
    D = sum(b-a for a,b in Z)
    assert sum(a+b for a,b in Z)==2*W and len(Z)==3*T-29
    old = 231628*W+158840*len(Z)
    new = old - C*D
    assert new == sum(A*(a+b)+2*C*(2-b) for a,b in Z)
    return W,D,(UNIT-old+2*A-1)//(2*A),(UNIT-new+2*A-1)//(2*A)


def census():
    for T,expected in [(11,(4,3,0)),(12,(14,37,2)),(13,(46,289,91))]:
        src = Path(__file__).resolve().parents[1]/f'flat-data/flat{T}.txt'
        rows = [bounds(T,line) for line in src.read_text().splitlines()]
        gains = Counter(new-old for w,d,old,new in rows)
        assert tuple(gains[j] for j in range(3))==expected and sum(expected)==len(rows)
        print(T,'gains',sorted(gains.items()),'new minimum',min(r[-1] for r in rows))
        print(T,'rule of 23',[i for i,r in enumerate(rows,1) if r[-1]+2*T >= 52])
        print(T,'by W, previous and current bound',
              sorted(Counter((w,old,new) for w,d,old,new in rows).items()))


def order30():
    pure = Path(__file__).resolve().parents[1]/'flat-data/check.py'
    enumerate_graphs = runpy.run_path(str(pure))['graphs']
    for T, expected in [(11,(2,2,0,0)),(12,(10,16,2,0)),(13,(35,148,34,1))]:
        w = 3*T-30
        rows = []
        for components in enumerate_graphs(T,w):
            W = D = 0
            for g in components:
                q = [v.bit_count() for v in g]
                W += sum(k*(k-1)//2 for k in q)
                D += sum(abs(q[i]-q[j]) for i,a in enumerate(g)
                         for j in range(i) if a>>j&1)
            rem = UNIT-231628*W-158840*w
            old = (rem+2*A-1)//(2*A)
            new = (rem+C*D+2*A-1)//(2*A)
            if new-old == 3:
                assert (old,new,W,D) == (21,24,9,18)
                assert sorted(sorted(v.bit_count() for v in g) for g in components) == (
                    [[0]] + [[1,1,1,3]]*3)
            rows.append((old,new))
        gains = Counter(new-old for old,new in rows)
        assert tuple(gains[j] for j in range(4))==expected and sum(expected)==len(rows)
        print(30,T,'gains',sorted(gains.items()),'minima',*map(min,zip(*rows)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_costs()
    test_arcs(32)
    census()
    order30()
