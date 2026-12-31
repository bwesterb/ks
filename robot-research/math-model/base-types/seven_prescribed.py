"""056bp28. Any prescribed pole and two arbitrary further bases."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from seven_plus_five import K, Radical, approximate, combine, cross, dot, old, valid

Q=10**7
ROT=(4,3,5,16,15,17,10,11,9,13,12,14,6,8,7,0,1,2,19,20,18)


def rotation():
    # Match the two Gram matrices after normalizing and choosing signs.
    assert sorted(ROT)==list(range(21))
    assert all(ROT[ROT[ROT[i]]]==i for i in ROT)
    norms=[dot(v,v) for v in old]
    signs={0:1}
    for _ in old:
        for i,j in combinations(range(21),2):
            a=dot(old[i],old[j])
            b=dot(old[ROT[i]],old[ROT[j]])
            assert not (a*a*norms[ROT[i]]*norms[ROT[j]]-b*b*norms[i]*norms[j])
            if a and (i in signs or j in signs):
                if i not in signs:
                    i,j=j,i
                s=signs[i]*a.sign()*b.sign()
                assert signs.setdefault(j,s)==s
    assert len(signs)==21
    assert {frozenset(ROT[i] for i in c) for c in valid}==set(map(frozenset,valid))


def image(t):
    return tuple(sorted(ROT[i] for i in t))


def support(A,p):
    return tuple(i for i,v in enumerate(A) if not dot(v,p))


def pairs(A):
    return {support(A,p):p for x,y in combinations(A,2) for p in [cross(x,y)]}


def forms(A,own):
    P=pairs(A)
    for t,p in P.items():
        u=(own[t],) if t in own else ()
        yield tuple(sorted((t,u,u)))
        for v in A:
            q=cross(p,v)
            if any(q):
                yield tuple(sorted((t,support(A,q),support(A,cross(p,q)))))
    for k in range(4):
        for c in combinations(range(len(A)),k):
            if all(dot(A[i],A[j]) for i,j in combinations(c,2)):
                yield ((),)*(3-k)+tuple((i,) for i in c)


def roots(p,q,r):
    # First slots in bases hitting p,q,r by perpendiculars. See 056bp26.
    v=cross(p,q)
    w=cross(p,v)
    C=-dot(q,r)*dot(v,v)
    B=dot(w,q)*dot(v,r)
    A=dot(w,q)*dot(w,r)-dot(q,r)*dot(w,w)
    assert C
    if not A:
        yield w
        if B:
            yield combine(B,v,-C,w)
    else:
        d=B*B-4*A*C
        if d.sign()>=0:
            for z in ([1,-1] if d else [1]):
                yield combine(2*A,v,Radical(-B,K(z),d),w)


def fixed(A,S):
    if all(len(x)==1 for x in S):
        p,q,r=[A[x[0]] for x in S]
        return [(u,cross(u,q),cross(u,cross(u,q))) for u in roots(p,q,r)]
    for i in range(3):
        if len(S[i])>=2:
            p=cross(A[S[i][0]],A[S[i][1]])
            for j in range(3):
                if i==j:
                    continue
                for a in S[j]:
                    q=cross(p,A[a])
                    if any(q):
                        v=[None]*3
                        v[i],v[j],v[3-i-j]=p,q,cross(p,q)
                        return [tuple(v)]
    return [None]


def rounded(v):
    return tuple(approximate(v))


def scalar(x,y):
    return sum(a*b for a,b in zip(x,y))


def det(a,b,c):
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def impossible(x,y,z):
    a,b,c=[max(0,abs(scalar(u,v))-4*Q) for u,v in combinations([x,y,z],2)]
    r=Q*Q
    return (a*a+b*b+c*c-r*r)*r+2*a*b*c>0


def sparse_one(t,A,F,q,j,G,s,k):
    # F fixed, G flexible. Deleted slots q,s. The clash is j,k.
    assert len(t)==1 and min(q,j,s,k)>=0
    v=cross(F[q],A[t[0]])
    x=F[j]
    h=3-s-k
    if len(G[h])>=2:
        z=cross(A[G[h][0]],A[G[h][1]])
        y=cross(x,z)
    elif G[k]:
        assert len(G[k])==len(G[h])==1
        y=cross(x,A[G[k][0]])
        z=cross(y,A[G[h][0]])
    else:
        assert len(G[h])==1
        b=A[G[h][0]]
        if not G[s]:
            assert impossible(rounded(x),rounded(v),rounded(b))
        else:
            assert len(G[s])==1
            r=cross(v,A[G[s][0]])
            y=cross(x,r)
            assert dot(cross(y,r),b).sign()
        return
    assert dot(cross(y,z),v).sign()


def verify(t,A,palette,shapes,own,stats):
    sparse=len(t)<2
    m=len(palette)
    full=(1<<m)-1
    assert m>0
    indices=range(3)
    neighbours=[set(support(A,x)) for x in A]
    choices={s:sum(1<<j for j,c in enumerate(palette) if c.isdisjoint(s))
             for S in shapes for s in S}
    rows=[]
    for S in shapes:
        extras=[]
        if sparse and all(own.get(s) not in t for s in S):
            extras=[i for i,s in enumerate(S)
                    if s not in own and (not t or neighbours[t[0]].isdisjoint(s))]
        for q in [-1]+extras:
            a=[0 if i==q else choices[S[i]] for i in indices]
            d=full^(a[0]|a[1]|a[2])
            c=2*d.bit_count()
            before=len(rows)
            for i in indices:
                u=a[i]&~(a[(i+1)%3]|a[(i+2)%3])
                if u and S[i] not in own:
                    rows.append((c+u.bit_count(),d,u,S,q,i))
            if d and len(rows)==before:
                rows.append((c,d,0,S,q,-1))
    rows.sort(reverse=True)

    @lru_cache(None)
    def solutions(S):
        return fixed(A,S)

    @lru_cache(None)
    def coords(S,i,j):
        return rounded(solutions(S)[i][j])

    @lru_cache(None)
    def point(b):
        return rounded(A[b])

    @lru_cache(None)
    def cross_square(a,b):
        return any(not neighbours[i].isdisjoint(b) for i in a)

    stats['marks']+=1
    stats['rows']+=len(rows)
    for index,(w,d,u,S,q,j) in enumerate(rows):
        if w<m:
            break
        for ri in range(index,len(rows)):
            z,b,r,T,s,k=rows[ri]
            if w+z<2*m:
                break
            stats['price']+=1
            if (d|b|(u&r))!=full:
                continue
            if (d|b)!=full and cross_square(S[j],T[k]):
                continue
            stats['cover']+=1
            for i,F in enumerate(solutions(S)):
                for l,G in enumerate(solutions(T)):
                    stats['roots']+=1
                    if F is not None and G is not None and len(t)==1 and min(q,s)>=0:
                        if abs(det(coords(S,i,q),coords(T,l,s),point(t[0])))>8*Q*Q:
                            stats['plane']+=1
                            continue
                    assert (d|b)!=full and j>=0 and k>=0,(t,S,q,j,T,s,k)
                    if F is not None and G is not None:
                        assert abs(scalar(coords(S,i,j),coords(T,l,k)))>4*Q,(t,S,q,j,T,s,k)
                    elif F is None and G is None:
                        stats['both']+=1
                        if sparse:
                            assert any(len(h)>=2 and h in T for h in S)
                        else:
                            assert t==(1,11,19) and S==T==((),(10,),(21,)) and j==k==0
                            x,v=A[10],A[21]
                            a=dot(v,x)
                            assert (2*a*a-dot(x,x)*dot(v,v)).sign()>0
                    elif sparse:
                        stats['one']+=1
                        if G is None:
                            sparse_one(t,A,F,q,j,T,s,k)
                        else:
                            sparse_one(t,A,G,s,k,S,q,j)
                    else:
                        stats['one']+=1
                        H,y,x=(S,j,coords(T,l,k)) if F is None else (T,k,coords(S,i,j))
                        assert not H[y] and sum(map(len,H))==2 and max(map(len,H))==1
                        assert impossible(x,*(point(h[0]) for h in H if h))


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rotation()
    own={support(old,p):i for i,p in enumerate(old)}
    shapes=sorted(set(forms(old,own)))
    P=pairs(old)
    assert len(own)==21 and len(shapes)==1877 and len(P)==96
    for marks in ([()]+[(i,) for i in range(21)],sorted(P)):
        stats=Counter()
        for t in marks:
            if min(t,image(t),image(image(t)))!=t:
                continue
            pal=[c for c in valid if c.isdisjoint(t)]
            if t not in P or t in own:
                verify(t,old,pal,shapes,own,stats)
            else:
                A=old+[P[t]]
                a={support(A,p):i for i,p in enumerate(A)}
                assert len(a)==22
                verify(t,A,[c|{21} for c in pal],sorted(set(forms(A,a))),a,stats)
        print(*(stats[k] for k in ['marks','rows','price','cover','roots','plane','one','both']),
              flush=True)


if __name__=='__main__':
    main()
