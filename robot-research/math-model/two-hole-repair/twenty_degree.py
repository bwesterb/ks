"""107zzb. Minimum degree at 20 or more available rays and weight 22."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path

import sympy as sp

from nineteen_available import lists, petersen, same, source as base
from nineteen_geometry import X, Y, Z, T, equations
from nineteen import rows, triples
from weight22_degree import source as exceptional, has_eight

HERE = Path(__file__).resolve().parent
SEEDS = [(18,14,15,6), (18,14,15,12), (19,3,5,18), (3,8,14,16),
         (8,3,2,18), (0,7,16,15), (16,0,6,11), (19,0,7,18), (15,18,13,19)]


def modify(s,changes):
    for a,b in changes:
        assert a in s,a
        s = s.replace(a,b)
    return s


def unit_solver():
    return modify(exceptional(),[
        ('excess>N-16','excess>2'),
        ('min(d/2,r)','min(d/2,2)'),
        ('d>6','d>7'),
        ('N<17||N>18','N!=19'),
        ('if(alpha[u]>4)','if(alpha[u]>5)'),
        ('for(r=2;r<=2;r++)','for(r=1;r<=1;r++)'),
        ('r==1&&n<12','r==1&&n<11'),
        ('if(ct.refuted(n,A.data(),6))return;',''),
    ])


def sized_solver(N,high):
    assert N in (20,21)
    assert not high or N == 20
    return modify(base(high),[
        ('array<uint8_t,19>',f'array<uint8_t,{N}>'),
        ('for(int i=0;i<19;i++)',f'for(int i=0;i<{N};i++)'),
        ('bit(19)-1',f'bit({N})-1'),
        ('18-n',f'{N-1}-n'),
        (('9<=n&&n<=12','10<=n&&n<=12') if high else
         ('11<=n&&n<=15','12<=n&&n<=15')),
    ])


def edges(A):
    return [sum(1<<j for j in v) for v in A]


def restore(w,A,stats):
    n = len(w)
    assert sum(w) == 19 and n in (18,19)
    tau = Counter(i for t in triples(A) for i in t)
    exc = {i for i in range(n) if tau[i] > w[i]}
    stats[n,len(exc),'input'] += 1
    if not exc:
        # The four uncovered rays in 073e already need four distinct lists.
        return
    if n == 19:
        for i,j in combinations(range(n),2):
            if exc-{i,j} or j in A[i] or A[i]&A[j] or len(A[i]) < 4 or len(A[j]) < 4:
                continue
            u = list(w)+[1]
            u[i] = u[j] = 2
            D = [r | ({n} if k in {i,j} else set()) for k,r in enumerate(A)] + [{i,j}]
            stats[n,len(exc),'two'] += 1
            assert has_eight(edges(D),u)
    if len(exc) > 1:
        return
    y, = exc
    assert w[y] == 1

    def masks(start,used,seen):
        yield used
        for i in range(start,n):
            if not seen & A[i]:
                yield from masks(i+1,used | {i},seen | A[i])

    # The second old neighbour of v has to be put back as a new ray.
    for M in masks(0,set(),set()):
        if M & A[y] or sum(w[i]+int(i == y) for i in M) < 2:
            continue
        u = list(w)+[1,1]
        u[y] = 2
        D = [r | ({n} if i in M else set()) | ({n+1} if i == y else set())
             for i,r in enumerate(A)] + [M | {n+1},{n,y}]
        if sum(u[i] for i in D[y]) < 5:
            continue
        t = triples(D)
        if not 4 <= len(t) <= 6:
            continue
        if any(k > u[i] for i,k in Counter(i for b in t for i in b).items()):
            continue
        stats[n,len(exc),'one'] += 1
        if has_eight(edges(D),u):
            continue
        assert list(lists(u,D))
        stats[n,len(exc),'listed'] += 1
        if petersen(D):
            stats[n,len(exc),'Petersen'] += 1
            continue
        yield u,D


def compare(paths,reps):
    stats = Counter()
    seen = set()
    for path in paths:
        with path.open() as f:
            for w,A in rows(f):
                if len(w) == 20:
                    assert max(w) == 3 and same((w,A),reps[-1])
                    stats[20,0,'input'] += 1
                else:
                    for case in restore(w,A,stats):
                        i, = [j for j,r in enumerate(reps[:-1]) if same(case,r)]
                        seen.add(i)
    for k in sorted(stats):
        print(*k,stats[k])
    assert seen == set(range(9))
    assert [stats[18,i,'input'] for i in range(3)] == [0,9,32]
    assert [stats[19,i,'input'] for i in range(3)] == [75,136,384]
    assert stats[20,0,'input'] == 1
    assert stats[18,1,'one'] == 328 and stats[19,1,'one'] == 7052
    assert stats[19,1,'two'] == 290 and stats[19,2,'two'] == 91
    assert stats[18,1,'listed'] == 0 and stats[19,1,'listed'] == 44


def eliminate(reps):
    for s,(_,A) in zip(SEEDS,reps[:-1],strict=True):
        _,E = equations(A,s)
        J = sp.groebner(E+[T*X*Y*(Y+Z)-1],T,X,Y,Z,domain=sp.QQ)
        assert list(J) == [1]

    w,A = reps[-1]
    P,E = equations(A,(12,19,4,2))
    assert any(sp.expand(e.subs(Z,0)+X*Y*(X+Y)) == 0 for e in E)
    J = sp.groebner(E+[T*X*Y*Z*(Y+Z)-1],T,X,Y,Z,domain=sp.QQ)
    a,b,h = [f for f in J if not f.has(T)]
    g = 4*Z**2+2*Z-1
    assert sp.expand(16*h-g**2) == 0

    def red(p):
        return sp.rem(sp.expand(p),g,Z,domain=sp.QQ)

    xx,yy = red(X-a),red(Y-b)
    assert xx == sp.Rational(1,4)-Z/2 and yy == Z
    V = [tuple(red(f.as_expr().subs({X:xx,Y:yy})) for f in P[j]) for j in range(len(A))]
    for j in (3,19):
        u,v = V[5],V[j]
        assert j not in A[5]
        assert red(xx*u[0]*v[0]+yy*u[1]*v[1]+u[2]*v[2]) == 0
    print('eliminated',len(reps))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--unit',type=Path)
    parser.add_argument('--high',type=Path)
    parser.add_argument('--check',type=Path,nargs='+')
    args = parser.parse_args()
    if args.unit:
        args.unit.write_text(unit_solver())
    if args.high:
        args.high.write_text(sized_solver(20,True))
    if args.check or not (args.unit or args.high):
        with (HERE/'twenty_degree.txt').open() as f:
            graphs = list(rows(f))
        if args.check:
            compare(args.check,graphs)
        eliminate(graphs)
