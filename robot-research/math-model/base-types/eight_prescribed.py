"""056bp31. A prescribed ray with one further arbitrary basis."""
from itertools import combinations,product
from eight_extreme import geometry,normal,dot


def check(which):
    G,A=geometry(which)
    adj=[{i for i,y in enumerate(A) if not dot(G,x,y)} for x in A]
    triples=[t for t in combinations(range(24),3)
             if all(i in adj[j] for i,j in combinations(t,2))]
    assert len(triples)==11
    palette=[]
    for row in product(range(3),repeat=8):
        c={3*i+q for i,q in enumerate(row)}
        if all(adj[i].isdisjoint(c) for i in c) and all(not c.isdisjoint(t) for t in triples):
            palette.append(c)

    def support(p):
        return tuple(i for i,s in enumerate(A) if not dot(G,p,s))

    poles={support(p):p for x,y in combinations(A,2) for p in [normal(G,x,y)]}
    marks=[()]+[(i,) for i in range(24)]+list(poles)
    masks={t:sum(1<<j for j,c in enumerate(palette) if c.isdisjoint(t)) for t in marks}
    assert min(masks.values())>0

    # For a fixed old-support triple, first test no deletion.
    # An effective deletion requires at least two marks on the pole.
    def test(S):
        M=[masks[t] for t in S]
        for t,pal in masks.items():
            if not (M[0]|M[1]|M[2])&pal:
                yield t,None
                continue
            for k in range(3):
                if not (M[(k+1)%3]|M[(k+2)%3])&pal:
                    assert len(t)>=2
                    yield t,k

    fixed=set()
    deletions=0
    for p in poles.values():
        for q in A:
            if q==p:
                continue
            h=normal(G,p,q)
            F=tuple(sorted((p,h,normal(G,p,h))))
            if F in fixed:
                continue
            fixed.add(F)
            for t,k in test([support(x) for x in F]):
                assert k is not None and dot(G,poles[t],F[k])
                deletions+=1

    # If all old supports have size <=1 and an obstruction is
    # possible, two (or three) distinct old targets suffice.
    counts=[0,0]
    for size in (2,3):
        for ids in combinations(range(24),size):
            if any(i in adj[j] for i,j in combinations(ids,2)):
                continue
            S=[(i,) for i in ids]+[()]*(3-size)
            for t,k in test(S):
                if k is None:
                    assert size==3
                    a,b,c=[A[i] for i in ids]
                    counts[0]+=1
                else:
                    if size==3:
                        continue  # Covered by the other two targets at size 2.
                    assert k==2
                    a,b,c=A[ids[0]],A[ids[1]],poles[t]
                    counts[1]+=1
                if len({a,b,c})<3:
                    continue
                x,y,z=dot(G,a,b),dot(G,b,c),dot(G,c,a)
                if x*y*z==0:
                    continue
                d,e,f=dot(G,a,a),dot(G,b,b),dot(G,c,c)
                assert d*e*f<x*x*f+y*y*d+z*z*e+2*abs(x*y*z)
    print(which+1,len(palette),len(marks),min(t.bit_count() for t in masks.values()),
          len(fixed),deletions,*counts)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for which in range(2):
        check(which)
