"""Whole-graph witnesses. Standard Python 3, with ../pentagon-cuts/hull.py."""
from pathlib import Path
from itertools import combinations
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'pentagon-cuts'))
from hull import tangent

def num(i,j):
    assert i != j
    return max(i,j)*(max(i,j)-1)//2+min(i,j)

def graph(s,removed):
    n=ord(s[0])-63
    assert 0<n<63 and (len(s)-1)==(n*(n-1)//2+5)//6
    A=[set() for _ in range(n)]
    for i,j in combinations(range(n),2):
        k=num(i,j)
        if ((ord(s[1+k//6])-63)>>(5-k%6))&1:
            A[i].add(j);A[j].add(i)
    for i,j in removed:
        A[i].remove(j);A[j].remove(i)
    return A

def bases(A):
    return [(i,j,k) for i,j,k in combinations(range(len(A)),3)
            if j in A[i] and k in A[i]&A[j]]

def rings(A):
    for a in range(len(A)):
        for b,e in combinations(sorted(v for v in A[a] if v>a),2):
            for c in sorted(v for v in A[b] if v>a and v!=e):
                for d in sorted(v for v in A[e]&A[c] if v>a and v!=b):
                    r=a,b,c,d,e
                    assert len(set(r))==5
                    yield [num(r[i-1],r[(i+1)%5]) for i in range(5)]

def rows(A):
    n=len(A)
    T=bases(A)
    for i in range(n):
        for v in range(i):
            yield 'zero' if v in A[i] else 'nonnegative',[num(i,v)],[-1],0
        for t in T:
            if i not in t:yield 'row',[num(i,v) for v in t],[1]*3,1
        for v in range(n):
            for w in sorted(A[v]):
                if w>v and i!=w and i!=v:yield 'edge',[num(i,v),num(i,w)],[1,1],1
        for v in sorted(A[i]):
            for w in sorted(A[v]-{i}):
                for u in sorted(A[w]-{v,i}):
                    if i<u:yield 'path',[num(i,w),num(i,u),num(v,u)],[-1]*3,-1
    for pp in rings(A):
        yield 'ring',pp,[1]*5,2
        for i in range(5):
            for p,q in [(1,1),(2,2),(1,3),(3,1)]:
                aa,b=tangent(i,p,q)
                yield 'new',pp,aa,b

def colourable(A):
    T=bases(A)
    def visit(O,Z):
        t=next((t for t in T if O.isdisjoint(t)),None)
        if t is None:return True
        return any(visit(O|{v},Z|A[v])for v in t if v not in Z)
    return visit(set(),set())

def check(path):
    C=json.loads(path.read_text())
    A=graph(C['g6'],C['removed'])
    n=len(A)
    assert all(len(A[i]&A[j])<=1 for i,j in combinations(range(n),2))
    d=C['denominator']
    assert type(d) is int and d>0
    x=C['point']
    assert len(x)==n*(n-1)//2 and all(type(v)is int and 0<=v<=d for v in x)
    if path.name.startswith('order28'):
        assert all(0<x[num(i,j)]<d for i,j in combinations(range(n),2) if j not in A[i])
        assert all(sum(x[j] for j in pp)<2*d for pp in rings(A))
    L=list(rows(A))
    for tag,pp,a,b in L:
        if tag=='new':continue
        lhs=sum(x[j]*v for j,v in zip(pp,a))
        if tag in ('zero','row'):assert lhs==d*b
        else:assert lhs<=d*b
    for pp in rings(A):
        D=2*d-sum(x[j] for j in pp)
        for j in pp:
            t=x[j]
            assert t>=D and (t-D)**2*d>=t*(t+D)**2
    total=[0]*len(x)
    rhs=new=0
    for i,m in C['multipliers'].items():
        tag,pp,a,b=L[int(i)]
        assert type(m)is int and (tag in ('zero','row') or m>=0)
        new+=int(tag=='new' and m>0)
        rhs+=m*b
        for j,v in zip(pp,a):total[j]+=m*v
    assert not any(total) and rhs<0
    print(path.name,n,'rays',sum(map(len,A))//2,'edges',len(bases(A)),'bases',
          len(list(rings(A))),'rings','colourable',colourable(A),
          'old passes, new rows used',new,'rhs',rhs)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    for name in ['angle-38.cert','order28-09.cert','order28-33.cert']:
        check(ROOT/name)
