"""056bp26. Exact directions and colour masks at the complete seven."""
from itertools import combinations
from complete_seven import G,edges
from seven_plus_three import palette
from eight_exact import Radical,K
one=K(1)
metric=G
rays,valid=palette()
assert len(valid)==24
old=[tuple(v if isinstance(v,K) else K(v) for v in p) for p in rays]


def dot(u,v):
    return sum(x*y*z for x,y,z in zip(u,v,metric))


def cross(u,v):
    x,y,z=u
    p,q,r=v
    a,b,c=metric
    return (b*c*(y*r-z*q),c*a*(z*p-x*r),a*b*(x*q-y*p))


def combine(k,u,h,v):
    return tuple(k*x+h*y for x,y in zip(u,v))


def support(p):
    return tuple(i for i,q in enumerate(old) if dot(p,q).sign()==0)


own={support(p):i for i,p in enumerate(old)}


def normal_candidates(poles):
    seen=set()
    for p in poles.values():
        for q in old:
            r=cross(p,q)
            if not any(r):
                continue
            f=(p,r,cross(p,r))
            sig=tuple(support(v) for v in f)
            key=tuple(sorted(sig))
            if key in seen:
                continue
            seen.add(key)
            h=sum(s in own for s in sig)
            if h<3:
                yield f,sig


def single_candidates():
    # As in 057n seven_more.py. One contact on each new ray, to three old rays, all distinct.
    for i,j,k in combinations(range(len(old)),3):
        p,q,r=old[i],old[j],old[k]
        if not (dot(p,q) and dot(q,r) and dot(p,r)):
            continue
        v=cross(p,q)
        w=cross(p,v)
        C=-dot(q,r)*dot(v,v)
        B=dot(w,q)*dot(v,r)
        A=dot(w,q)*dot(w,r)-dot(q,r)*dot(w,w)
        assert C
        if not A:
            choices=[w]
            if B:
                choices.append(combine(B,v,-C,w))
        else:
            delta=B*B-4*A*C
            if delta.sign()<0:
                continue
            choices=[combine(2*A,v,Radical(-B,sign*one,delta),w)
                     for sign in ([1,-1] if delta else [1])]
        for u in choices:
            m=cross(u,q)
            n=cross(u,m)
            f=(u,m,n)
            if all(support(x)==(y,) for x,y in zip(f,(i,j,k))):
                yield f,((i,),(j,),(k,))


def approximate(p):
    size=10**7
    norm=dot(p,p)
    assert norm.sign()==1
    for v,w in zip(p,metric):
        val=v*v*w*(size*size)
        l,h=0,size+1
        while h-l>1:
            m=(l+h)//2
            if (val-norm*(m*m)).sign()>=0:
                l=m
            else:
                h=m
        yield v.sign()*l


def blocks(sig):
    h={own[s] for s in sig if s in own}
    return tuple(sum(1<<j for j,c in enumerate(valid)
                     if h.isdisjoint(c) and not c.isdisjoint(t))
                 for t in sig)


def emit(f,masks):
    print(*masks,*(j for p in f for j in approximate(p)))


def main():
    poles={}
    for x,y in combinations(old,2):
        p=cross(x,y)
        poles[support(p)]=p
    print(len(old))
    for p in old: print(*approximate(p))
    assert len(poles)==96
    for method,n in ((normal_candidates(poles),930),(single_candidates(),358)):
        data=list(method)
        assert len(data)==n
        print(len(data))
        for f,sig in data: emit(f,blocks(sig))

    print(len(poles))
    for sig,p in sorted(poles.items()):
        v=old[sig[0]]
        w=cross(p,v)
        m=blocks((sig,(),()))[0]
        emit((p,v,w),(m,0,0))
    targets=[sum(1<<j for j,c in enumerate(valid) if i in c) for i in range(len(old))]
    print(*targets)
    E=edges()
    pairs=[q for q in combinations(range(len(old)),2) if q not in E]
    print(len(pairs))
    for i,j in pairs: print(i,j)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
