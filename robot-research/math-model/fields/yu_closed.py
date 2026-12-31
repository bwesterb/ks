"""Generate the palettes and supported triangle tables for 049zd.

Write this stream followed by the outside graph6 words to yu_closed.
All placement calculations use exact integers, with possible square
roots appearing as field labels.
"""
import yu_quadrants as q
from yu_quadrants import y,Y
from functools import lru_cache
from itertools import product, combinations, permutations

C=sorted(y.C)
Z=set(Y)|set(C)
def seeds(P):
 V={p for p in P if p in C}
 for S in q.seeds(Y):
    yield S | {v for v in V if all(y.dot(v,p) for p in S)}

def bodyless(P):
    V={p for p in P if p in C}
    axes=[p for p in Y if y.dot(p,p)==1]
    planes=[p for p in Y if y.dot(p,p)==2]
    for a in axes:
        for b,c in combinations([u for u in planes if y.dot(u,a)],2):
            if y.dot(b,c):
                S={a,b,c}
                yield S | {v for v in V if all(y.dot(v,p) for p in S)}

old=list(seeds(Z))+list(bodyless(Z))
assert len(set(map(frozenset,old)))==len(old)==24
for s in old:
    assert all(y.dot(a,b) for a,b in combinations(s,2))
    for T in combinations(Z,3):
        if all(not y.dot(a,b) for a,b in combinations(T,2)):
            assert len(s.intersection(T))==1
for a,b in combinations(Z,2):
    assert any(a not in s and b not in s for s in old)
for a in Z:
    assert any(a in s for s in old)
for i,p in enumerate((*Y,*C)):
 u=(0 if i<13 else 1+next(j for j,v in enumerate(sorted(q.bodies)) if not y.dot(p,v)))
 print(*p,u,sum(1<<j for j,s in enumerate(old)if p in s))

# A fully supported triangle has three distinct nonperpendicular
# supports. Require only Y and its three prescribed supports to be
# present at this point.
def ff(P):
 out=[]
 old={y.rational(x)for x in Z}
 for a,b,c in combinations(sorted(P),3):
    if all(y.dot(v,w) for v,w in combinations([a,b,c],2)):
       for d,T in y.roots(a,b,c):
           if old.intersection(T):continue
           if any({p for p in (set(Y)|{a,b,c}) if not y.dot(p,u) and not y.dot(p,v)}!={r} for r,(u,v)in zip([a,b,c],T)):continue
           out.append((d,T,(a,b,c)))
 return out

L=(*Y,*C)
allF=ff(Z)
assert len(allF)==900
A=sorted({tuple(L.index(p)for p in t)for d,T,t in allF})
print(len(A))
for t in A: print(*t)

@lru_cache(maxsize=None)
def supports(z):
  x,X=z
  return {p for p in (Z) if not y.dot(p,x) and not y.dot(p,X)}

@lru_cache(maxsize=None)
def adjacent(d,a,b):
  (x,X),(u,U)=a,b
  return not (y.dot(x,u)+d*y.dot(X,U)) and not (y.dot(X,u)+y.dot(x,U))

def labels(X,x,A):
    a=X[A.index(x)]
    return (L.index(a),*sorted(L.index(v)for v in X if v!=a))

# Two supported triangles sharing a slot or having a contact.
# Store the slot of attachment first in each triple. In the case
# of a contact distinguish a common support from distinct supports.
out=set()
for (d,A,X),(e,B,W)in combinations(allF,2):
 if d!=e:continue
 if set(A)&set(B):
    if len(set(A)&set(B))!=1:continue
    typ=0
    x,=set(A)&set(B)
    z=x
 else:
    pairs=[(x,z)for x in A for z in B if adjacent(d,x,z)]
    if not pairs:continue
    assert len(pairs)==1
    x,z=pairs[0]
    typ=2 if X[A.index(x)]==W[B.index(z)] else 1
 U=set(Y)|set(X)|set(W)
 if any(len(supports(t)&U)>1 for t in A+B):continue
 alpha=labels(X,x,A)
 beta=labels(W,z,B)
 if typ in [0,2]: assert alpha[0]==beta[0]
 out.add((typ,*alpha,*beta))
 out.add((typ,*beta,*alpha))
assert len(out)==2778
print(len(out))
for row in sorted(out):print(*row)
for p,s in product(permutations(range(3)),product([1,-1],repeat=2)):
 def image(x):return y.norm(tuple(a*x[j] for a,j in zip((1,*s),p)))
 print(*(L.index(image(x))for x in L))
