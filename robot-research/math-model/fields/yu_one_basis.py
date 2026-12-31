"""Generate one-basis support signatures for 049zg.

Use argument 'mixed' for a basis with one old ray, or 'triangle' for
a basis disjoint from the initial set. The two streams are read by
yu_one_basis.cpp together with the common tables from yu_closed.py.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
import sys
from yu_quadrants import y,Y

C=sorted(y.C)
Z=set(Y)|set(C)
L=(*Y,*C)
M=list(product(permutations(range(3)),product([1,-1],repeat=2)))
D={y.perp(p,r) for p,r in combinations(Z,2)}-Z
assert len(D)==72


def image(x,p,s):
    return y.norm(tuple(a*x[j] for a,j in zip((1,*s),p)))


def mask(I):
    return sum(1<<L.index(x) for x in I)


def transform(A,p,s):
    u,d,e=A
    return (image(u,p,s),*sorted([image(d,p,s),image(e,p,s)]))


def mixed():
    out=set()
    for d in D:
        for p in Z:
            if y.dot(d,p):
                continue
            t=y.perp(d,p)
            if t not in Z:
                out.add((p,*sorted((d,t))))
    shapes=sorted(T for T in out if all(transform(T,*m)>=T for m in M))
    assert len(shapes)==8
    for p,d,e in shapes:
        extra={u for u in C if p!=u and not y.dot(u,d)*y.dot(u,e)}
        required=not any(p!=u and not y.dot(u,d)*y.dot(u,e) for u in Y)
        group=[m for m in M if transform((p,d,e),*m)==(p,d,e)]
        for t in range(int(required),len(extra)+1):
            # The case with all four is already the 049q subgraph.
            if t==4:
                assert p==(0,0,1)
                continue
            for r in combinations(sorted(extra),t):
                if not all(tuple(sorted(image(x,*m) for x in r))>=r for m in group):
                    continue
                W=[m for m in group if image(d,*m)==d
                   and {image(x,*m) for x in r}==set(r)]
                inc=(set(r)|{p})-set(Y)
                exc=extra-set(r)
                yield p,d,e,inc,exc,sum(1<<M.index(m) for m in W)


def tables(p,d,e,inc,exc,s):
    """Same root and contact tests as 049zd, with two more labels."""
    print(L.index(p),*d,*e,s,mask(inc),mask(exc))
    R=(*L,d,e)
    W=(Z-exc)|{d,e}
    base=set(Y)|inc|{d,e}
    taken={y.rational(a) for a in R}

    @lru_cache(maxsize=None)
    def supports(z):
        x,X=z
        return {p for p in W if not y.dot(p,x) and not y.dot(p,X)}

    @lru_cache(maxsize=None)
    def adjacent(k,a,b):
        (x,X),(u,U)=a,b
        return not (y.dot(x,u)+k*y.dot(X,U)) and not (y.dot(X,u)+y.dot(x,U))

    def labels(X,x,A):
        a=X[A.index(x)]
        return (R.index(a),*sorted(R.index(v) for v in X if v!=a))

    allF=[]
    for t in combinations(sorted(W),3):
        if all(y.dot(v,w) for v,w in combinations(t,2)):
            for k,T in y.roots(*t):
                if taken.intersection(T):
                    continue
                if any(supports(z)&(base|set(t))!={r} for z,r in zip(T,t)):
                    continue
                allF.append((k,T,t))
    A=sorted({tuple(R.index(p) for p in t) for k,T,t in allF})
    print(len(A))
    for row in A:
        print(*row)
    out=set()
    for (k,A,X),(j,B,W2) in combinations(allF,2):
        if k!=j:
            continue
        if set(A)&set(B):
            if len(set(A)&set(B))!=1:
                continue
            typ=0
            x,=set(A)&set(B)
            z=x
        else:
            pairs=[(x,z) for x in A for z in B if adjacent(k,x,z)]
            if not pairs:
                continue
            assert len(pairs)==1
            x,z=pairs[0]
            typ=2 if X[A.index(x)]==W2[B.index(z)] else 1
        U=base|set(X)|set(W2)
        if any(len(supports(t)&U)>1 for t in A+B):
            continue
        alpha=labels(X,x,A)
        beta=labels(W2,z,B)
        if typ in [0,2]:
            assert alpha[0]==beta[0]
        out.add((typ,*alpha,*beta))
        out.add((typ,*beta,*alpha))
    print(len(out))
    for row in sorted(out):
        print(*row)


def tripshape():
    """A slot with two supports, and a second with at least one."""
    triples=set()
    for d in D:
        for p in Z:
            if not y.dot(d,p):
                continue
            t=y.perp(d,p)
            u=y.perp(d,t)
            if t not in Z and u not in Z:
                triples.add(tuple(sorted((d,t,u))))
    return sorted(T for T in triples
                  if all(tuple(sorted(image(x,*m) for x in T))>=T for m in M))


def tripsets(T):
    near={v for v in C if any(not y.dot(v,x) for x in T)}
    for k in range(len(near)+1):
        for t in combinations(sorted(near),k):
            V=set(Y)|set(t)
            S=tuple(sorted(tuple(sorted(v for v in V if not y.dot(x,v))) for x in T))
            sizes=sorted(len(q) for q in S)
            if sizes[-1]>=2 and sizes[-2]>=1:
                yield S,t


def canonical(S):
    return min(tuple(sorted(tuple(sorted(image(x,*m) for x in U)) for U in S))
               for m in M)


def supported(t):
    """Three singleton supports. Use the actual root test of 049zd."""
    if len(t)<3:
        return True
    for d,T in y.roots(*t):
        if any(y.rational(x) in T for x in Z):
            continue
        if all({v for v in set(Y)|set(t) if not y.dot(v,u) and not y.dot(v,w)}=={p}
               for p,(u,w) in zip(t,T)):
            return True
    return False


def descriptors():
    records={}

    def emit(S,ban=()):
        old=canonical(S)
        if old in records:
            return
        group=sum(1<<j for j,m in enumerate(M)
                  if all({image(x,*m) for x in r}==set(r) for r in S)
                  and {image(x,*m) for x in ban}==set(ban))
        records[old]=tuple([mask(z) for z in S]+[group,mask(ban)])

    for T in tripshape():
        for S,t in tripsets(T):
            absent={p for p in C if p not in t and any(not y.dot(p,x) for x in T)}
            emit(S,absent)
    cut=len(records)
    # A single supported slot with two or more supports.
    for x in sorted(D):
        R={p for p in C if not y.dot(p,x)}
        U={p for p in Y if not y.dot(p,x)}
        for k in range(2-len(U),len(R)+1):
            for A in combinations(sorted(R),k):
                emit((sorted(U|set(A)),(),()),R-set(A))
    # No slot has two supports.
    for k in range(4):
        for t in combinations(sorted(Z),k):
            if any(not y.dot(x,w) for x,w in combinations(t,2)):
                continue
            if supported(t):
                emit(tuple((x,) for x in t)+((),)*(3-k))
    return cut,list(records.values())


if __name__=="__main__":
    if sys.argv[1:]==["mixed"]:
        shapes=list(mixed())
        assert len(shapes)==14
        for row in shapes:
            tables(*row)
    elif sys.argv[1:]==["triangle"]:
        a,b=descriptors()
        assert a==67 and len(b)==126
        print(a,len(b))
        for row in b:
            print(*row)
    else:
        sys.exit("Specify mixed or triangle")
