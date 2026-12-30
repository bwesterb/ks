"""Exact three-ring witness. Standard library only."""
from fractions import Fraction as Q
from itertools import permutations, combinations

def edge(u,v):
    return tuple(sorted((u,v)))

A = (0,1,5,6,4)
B = (0,1,2,3,4)
C = (1,2,7,8,0)

def rim(R):
    return frozenset(edge(R[i-1],R[i]) for i in range(5))

def ds(R):
    return [edge(R[i-1],R[(i+1)%5]) for i in range(5)]

E = rim(A) | rim(B) | rim(C)
assert set(ds(A)) & set(ds(B)) == {ds(B)[0]} == {ds(A)[0]}
assert set(ds(C)) & set(ds(B)) == {ds(B)[1]} == {ds(C)[0]}
assert not set(ds(A)) & set(ds(C))
assert all(sum(edge(a,v) in E and edge(b,v) in E for v in range(9))<=1
           for a,b in combinations(range(9),2))
assert {rim(R) for R in permutations(range(9),5) if rim(R)<=E}=={rim(A),rim(B),rim(C)}
assert not any(set(combinations(t,2))<=E for t in combinations(range(9),3))

def x(z):
    return tuple(Q(1,1+v) for v in z)

def vertex(i):
    return tuple(Q(int(j in {(i+2)%5,(i+3)%5})) for j in range(5))

def coords(X):
    D=2-sum(X)
    return D,[1-X[i-1]-X[(i+1)%5]-D for i in range(5)]

def check_pair(R,S,k,parts):
    assert sum(m for m,X,Y in parts)==15
    for m,X,Y in parts:
        assert m>0 and X[0]==Y[k]
        for W in [X,Y]:
            assert all(W[i]==(1-W[i-2])*(1-W[i-3]) for i in range(5))
    assert tuple(sum(m*X[i] for m,X,Y in parts)/15 for i in range(5))==R
    assert tuple(sum(m*Y[i] for m,X,Y in parts)/15 for i in range(5))==S

outer = tuple(Q(t,15) for t in [6,4,3,7,9])
middle = tuple(Q(t,15) for t in [6,6,6,5,6])
P=x([1,2,3,2,1])
P2=x([2,1,1,2,3])
check_pair(outer,middle,0,[(12,P,P),(1,vertex(1),vertex(0)),(2,vertex(1),vertex(4))])
check_pair(outer,middle,1,[(12,P,P2),(1,vertex(1),vertex(1)),(2,vertex(1),vertex(2))])
check_pair(outer,outer,0,[(12,P,P),(3,vertex(1),vertex(1))])

d,w=coords(outer)
D,W=coords(middle)
print('outer',d,w,'middle',D,W)
assert 6*w[0]+w[2]+2*w[3]-13*d==0
assert W[3]==2*D and D==Q(1,15)
print('Three-ring cut excess:',5*D-2*W[3])
