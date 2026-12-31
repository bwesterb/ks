"""Further frames near the three rigid seven-base patterns in 057n."""
from itertools import combinations
from math import lcm
from collections import Counter
import sys
from eight_exact import Radical

CASE=int(sys.argv[1])
assert CASE in (0,1,2)
if CASE:
    import near_exact as source
    mod=(1,-1,0,0) if CASE==1 else (1,0,-1)
else:
    import seven_exact as source
    mod=(2,0)
D=len(mod)


class Ring:
    """Integer polynomials in the real root, in degrees below D."""
    __slots__=("v",)

    def __init__(s,v):
        s.v=tuple(v) if not isinstance(v,int) else (v,)+(0,)*(D-1)

    def __bool__(s):
        return any(s.v)

    def __add__(s,t):
        if isinstance(t,int):
            t=Ring(t)
        if isinstance(t,Ring):
            return Ring(tuple(x+y for x,y in zip(s.v,t.v)))
        return NotImplemented

    __radd__=__add__

    def __neg__(s):
        return Ring(tuple(-x for x in s.v))

    def __sub__(s,t):
        return s+(-t)

    def __rsub__(s,t):
        return t+(-s)

    def __mul__(s,t):
        if isinstance(t,int):
            return Ring(tuple(x*t for x in s.v))
        if not isinstance(t,Ring):
            return NotImplemented
        v=[0]*(2*D-1)
        for i,x in enumerate(s.v):
            for j,y in enumerate(t.v):
                v[i+j]+=x*y
        for i in reversed(range(D,2*D-1)):
            for j,z in enumerate(mod):
                v[i-D+j]+=v[i]*z
        return Ring(v[:D])

    __rmul__=__mul__

    def sign(s):
        return (source.K(s.v) if CASE else source.K(*s.v)).sign()


def integral(p):
    scale=lcm(*(x.d for x in p))
    return tuple(Ring(x.v if CASE else (x.a,x.b))*(scale//x.d) for x in p)


one,zero=Ring(1),Ring(0)
metric=integral(source.metric)
labels=list(dict.fromkeys(x for f in source.frames for x in f))
old=[integral(x) for x in labels]
where={k:[(i,j) for i,f in enumerate(source.frames) for j,x in enumerate(f)
          if x==p] for k,p in enumerate(labels)}
frames=[tuple(old[labels.index(p)] for p in f) for f in source.frames]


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
initial=tuple(tuple(support(p) for p in f) for f in frames)


def contacts(sig):
    same={i for s in sig if s in own for i,_ in where[own[s]]}
    return sorted((i,k,j) for j,s in enumerate(sig) for x in s for i,k in where[x] if i not in same)


def normal_candidates(poles):
    seen={tuple(sorted(sig)) for sig in initial}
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
            touch=contacts(sig)
            h=sum(s in own for s in sig)
            if len(touch)>=3 or h:
                yield f,touch,h


def single_candidates():
    # One contact on each new ray, to three old rays, all distinct.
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
                yield f,contacts(((i,),(j,),(k,))),0


STEPS=24


def rotating(poles):
    for s,p in poles.items():
        h=int(s in own)
        if h:
            continue
        touch=contacts((s,(),()))
        if len(touch)<3:
            continue
        v=old[s[0]]
        w=cross(p,v)
        # v and w are perpendicular mates. Scale them to the same norm.
        V,W=dot(v,v),dot(w,w)
        root=Radical(zero,one,V*W)
        for k in range(-STEPS,STEPS):
            f=(p,combine(STEPS*W,v,k*root,w),combine(-k*W,v,STEPS*root,w))
            yield f,touch,h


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


def emit(f,touch):
    for p in f:
        print(*approximate(p))
    print(len(touch))
    for t in touch:
        print(*t)



def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert len(own)==len(old)==20+bool(CASE)
    poles={}
    for x,y in combinations(old,2):
        p=cross(x,y)
        poles[support(p)]=p
    print(CASE)
    for f,sig in zip(frames,initial):
        emit(f,contacts(sig))
    methods=(normal_candidates(poles),single_candidates(),rotating(poles))
    expected=[
        ((721,103,17),(396,0,0),(240,0,0)),
        ((935,127,20),(485,0,0),(48,0,0)),
        ((914,127,20),(461,0,0),(96,0,0)),
    ]
    for method,want in zip(methods,expected[CASE]):
        count=Counter()
        for f,touch,h in method:
            print(1,h)
            emit(f,touch)
            count[h]+=1
        print(0)
        assert count==Counter(dict(enumerate(want)))


if __name__=="__main__":
    main()
