"""056bp37. Geometry, old colours and an exact order-three isometry."""
from collections import Counter
from itertools import combinations
from complete_seven import dot, normal, support, poles, edges
from seven_plus_three import palette


A,C=palette()
own={support(A,t):i for i,t in enumerate(A)}
D={t:p for t,p in poles(A).items() if t not in own}
E=edges()


def pairs(t):
    return [e for e in combinations(t,2) if e in E]


def check():
    assert len(own)==21 and len(D)==75 and len(C)==24
    assert Counter((len(t),len(pairs(t)))for t in D)=={(2,0):63,(2,1):9,(3,0):3}
    adj={s:{t for t,q in D.items() if not dot(p,q)} for s,p in D.items()}
    assert sum(map(len,adj.values()))==30
    mixed=0
    anchors=[]
    for t,neighbours in adj.items():
        assert len(neighbours)<=2
        if pairs(t) or len(t)==3:
            assert not neighbours
        if pairs(t):
            anchors.append(t)
        common=sum(bool(set(s)&set(t)) for s in neighbours)
        assert common<=1
        mixed+=common
    assert mixed==6
    count=0
    for s,t in combinations(anchors,2):
        x=normal(D[s],D[t])
        if support(A,x) in own:
            continue
        count+=1
        assert not support(A,x)
        assert sum(not dot(x,D[u]) for u in anchors)==2
    assert count==30


def mask(s):
    return sum(1<<j for j in s)


def rotation():
    p=(4,3,5,16,15,17,10,11,9,13,12,14,6,8,7,0,1,2,19,20,18)
    assert sorted(p)==list(range(21))
    assert all(p[p[p[i]]]==i for i in p)
    # Map the first old basis to its image. Use one more ray to choose scales.
    axes=A[:3]
    new=[A[p[i]] for i in range(3)]
    assert all(not dot(x,y) for x,y in combinations(new,2))

    def coeff(x,u):
        # Coordinates multiplied by the product of the three squared norms.
        n=[dot(q,q) for q in u]
        return [dot(x,q)*n[i-2]*n[i-1] for i,q in enumerate(u)]

    r=next(i for i,x in enumerate(A) if all(coeff(x,axes)))
    c=coeff(A[r],axes)
    d=coeff(A[p[r]],new)
    scaled=[[x*d[i]*c[i-2]*c[i-1] for x in q] for i,q in enumerate(new)]
    assert all(any(q) for q in scaled)
    assert all(not (dot(x,x)*dot(axes[0],axes[0])-dot(scaled[0],scaled[0])*dot(y,y))
               for x,y in zip(scaled,axes))
    for j in p:
        z=coeff(A[j],axes)
        y=[sum(a*b for a,b in zip(z,q)) for q in zip(*scaled)]
        assert any(y) and not any(normal(y,A[p[j]]))
    return p


def emit():
    check()
    p=rotation()
    modulus,r=16007,2111
    assert (r**3+r*r-r-2)%modulus==0

    def reduce(v):
        if isinstance(v,int):
            return v%modulus
        return (v.x+r*(v.y+r*v.z))%modulus

    fixed=list(D.values())
    same=[(i+22,j+22) for i,j in combinations(range(len(D)),2)
          if not dot(fixed[i],fixed[j])]
    print(18,21,len(C),len(D),len(same))
    print(*(mask(support(A,x)) for x in A))
    print(*(mask(c) for c in C))
    print(*(mask(t) for t in D))
    for i,j in same:
        print(i,j)
    print(r,r,1)
    for x in [*A,*fixed]:
        print(*map(reduce,x))
    S=[(i,) for i in range(21)]+[()]+list(D)

    def representative(k,t):
        i=S.index(tuple(sorted(p[j] for j in t)))
        j=S.index(tuple(sorted(p[p[j]] for j in t)))
        return int(k<=min(i,j))

    print(*(representative(k,t) for k,t in enumerate(S)))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    emit()
