"""Exact eight-frame coordinates and finite candidates for 057k."""
import sys
from collections import Counter
from itertools import combinations
from functools import lru_cache

from nine import EIGHT
import orders


def rigidity():
    s,M=EIGHT
    n,d,W,F=orders.matrices(s,M)
    assert n==8 and d==127
    d,E,L=orders.constraints(s,M)
    pairs=[]
    for i,j in combinations(range(n),2):
        if s[n*i+j]=='.':
            continue
        singles=sorted(x[0] for x in W[i,j].values() if len(x)==1)
        assert len(singles)==4
        pairs.extend([tuple(singles[:2]),tuple(singles[2:])])
    assert len(pairs)==50

    while True:
        Q=orders.quotient(d,E,True)
        mate={}
        old=len(E)
        for i,j in pairs:
            for a,b in [(i,j),(j,i)]:
                k=mate.setdefault(tuple(Q[a]),b)
                if Q[k]!=Q[b]:
                    v=[0]*d
                    v[k],v[b]=1,-1
                    E.add(tuple(v))
        if old==len(E):
            break

    def relation(**terms):
        return all(not sum(c*Q[int(i[1:])][t] for i,c in terms.items())
                   for t in range(len(Q[0])))

    assert (57,58) in pairs
    assert relation(w57=1,w58=-1)
    assert relation(w57=1,w1=1,w2=-1,w3=1)
    assert relation(w13=1,w0=1,w57=-1)
    assert relation(w12=5,w1=-1,w0=4,w57=-6)

    basis={}
    def reduce_row(row):
        for k,r in sorted(basis.items()):
            if row[k]:
                row=[r[k]*x-row[k]*y for x,y in zip(row,r)]
        return row

    def add(row):
        row=reduce_row(row)
        if any(row):
            basis[next(i for i,v in enumerate(row) if v)]=row

    for k in range(4):
        add(Q[k])
    for i,j in pairs:
        assert not any(reduce_row([x-y for x,y in zip(Q[i],Q[j])]))
        add(Q[i])
        add(Q[j])


@lru_cache(None)
def bracket(bits):
    h=2**bits
    lo,hi=h,2*h
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3+m**2*h<m*h*h+2*h**3:
            lo=m
        else:
            hi=m
    return lo,hi,h


class K:
    """An element of Z[a] for a^3 = 2+a−a^2."""
    __slots__=("x","y","z")

    def __init__(self,x=0,y=0,z=0):
        self.x,self.y,self.z=x,y,z

    def __bool__(s):
        return bool(s.x or s.y or s.z)

    def __add__(s,t):
        if type(t) is int:
            return K(s.x+t,s.y,s.z)
        if type(t) is K:
            return K(s.x+t.x,s.y+t.y,s.z+t.z)
        return NotImplemented

    __radd__=__add__

    def __neg__(s):
        return K(-s.x,-s.y,-s.z)

    def __sub__(s,t):
        return s+(-t)

    def __rsub__(s,t):
        return t+(-s)

    def __mul__(s,t):
        if type(t) is int:
            return K(s.x*t,s.y*t,s.z*t)
        if type(t) is K:
            r=s.z*t.z
            q=s.y*t.z+s.z*t.y-r
            return K(s.x*t.x+2*q,
                     s.x*t.y+s.y*t.x+q+2*r,
                     s.x*t.z+s.y*t.y+s.z*t.x+r-q)
        return NotImplemented

    __rmul__=__mul__

    def sign(s):
        if not s:
            return 0
        for bits in (96,192,384,768,1536):
            l,u,h=bracket(bits)
            xl=l if s.y>=0 else u
            zl=l if s.z>=0 else u
            if (s.x*h+s.y*xl)*h+s.z*zl*zl>0:
                return 1
            xu=u if s.y>=0 else l
            zu=u if s.z>=0 else l
            if (s.x*h+s.y*xu)*h+s.z*zu*zu<0:
                return -1
        raise ArithmeticError("Refine the root bound")


class Radical:
    """u+v sqrt(d). Each candidate uses one nonnegative radicand."""
    __slots__=("u","v","d")
    def __init__(self,u,v,d):
        self.u,self.v,self.d=u,v,d

    def __add__(s,t):
        if type(t) is Radical:
            assert s.d is t.d
            return Radical(s.u+t.u,s.v+t.v,s.d)
        return Radical(s.u+t,s.v,s.d)

    __radd__=__add__

    def __neg__(s):
        return Radical(-s.u,-s.v,s.d)

    def __sub__(s,t):
        return s+(-t)

    def __rsub__(s,t):
        return t+(-s)

    def __mul__(s,t):
        if type(t) is Radical:
            assert s.d is t.d
            return Radical(s.u*t.u+s.v*t.v*s.d,s.u*t.v+s.v*t.u,s.d)
        return Radical(s.u*t,s.v*t,s.d)

    __rmul__=__mul__

    def sign(s):
        a,b=s.u.sign(),s.v.sign()
        if not b or not s.d:
            return a
        if not a or a==b:
            return b
        return a*(s.u*s.u-s.v*s.v*s.d).sign()


one,zero=K(1),K()
a=K(0,1)
T=a*a-a
metric=(T,2*T,K(2))


def dot(u,v):
    return sum(x*y*z for x,y,z in zip(u,v,metric))


def cross(u,v):
    x,y,z=u
    p,q,r=v
    return (2*(y*r-z*q),z*p-x*r,T*(x*q-y*p))


def combine(k,u,h,v):
    return tuple(k*x+h*y for x,y in zip(u,v))


def geometry():
    A=((one,zero,zero),(zero,one,zero),(zero,zero,one))
    b0,b1=(zero,one,T),(one,-one,one)
    b2=cross(b0,b1)
    frames=[A,(b0,b1,b2)]
    for v,w in [((zero,one,-a-a*a),b1),((zero,one,-T),b1),
                ((one,zero,a*a-1),b0),((one,zero,-one),b2),
                ((2*one,T-1,zero),b0)]:
        u=cross(v,w)
        frames.append((v,u,cross(v,u)))
    f1=cross(frames[2][0],frames[5][0])
    f0=cross(f1,b0)
    frames.insert(5,(f0,f1,cross(f0,f1)))
    return frames


frames=geometry()
old=[p for f in frames for p in f]


def support(p):
    return tuple(i for i,q in enumerate(old) if dot(p,q).sign()==0)


own={support(p):i for i,p in enumerate(old)}
initial=tuple(tuple(support(p) for p in f) for f in frames)


def contacts(sig):
    same={own[s]//3 for s in sig if s in own}
    return sorted((i//3,i%3,j) for j,s in enumerate(sig) for i in s
                  if i//3 not in same)


def check():
    assert len(own)==24
    assert all(dot(p,p).sign()==1 for p in old)
    assert all(not dot(p,q) for f in frames for p,q in combinations(f,2))
    assert sum(all(not dot(p,q) for p,q in combinations(f,2))
               for f in combinations(old,3))==8
    s=EIGHT[0]
    for j,sig in enumerate(initial):
        want=[(i,int(s[8*i+j]),int(s[8*j+i])) for i in range(8)
              if s[8*i+j].isdigit()]
        assert contacts(sig)==want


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
            if len(touch)>=3:
                yield f,touch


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
                yield f,[(i//3,i%3,0),(j//3,j%3,1),(k//3,k%3,2)]


STEPS=24


def rotating(poles):
    for s,p in poles.items():
        if s in own or len(s)<3:
            continue
        assert len(s)==3
        v=old[s[0]]
        w=cross(p,v)
        # v and w are perpendicular mates. Scale them to the same norm.
        V,W=dot(v,v),dot(w,w)
        root=Radical(zero,one,V*W)
        for k in range(-STEPS,STEPS):
            f=(p,combine(STEPS*W,v,k*root,w),combine(-k*W,v,STEPS*root,w))
            yield f,[(i//3,i%3,0) for i in s]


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
    rigidity()
    check()
    poles={}
    for x,y in combinations(old,2):
        p=cross(x,y)
        poles[support(p)]=p
    assert len(poles)==131
    for f,sig in zip(frames,initial):
        emit(f,contacts(sig))
    expected=({3:1451,4:117,5:7},{3:774},{3:240})
    methods=(normal_candidates(poles),single_candidates(),rotating(poles))
    for method,want in zip(methods,expected):
        count=Counter()
        for f,touch in method:
            print(1)
            emit(f,touch)
            count[len(touch)]+=1
        print(0)
        assert count==want


if __name__=="__main__":
    main()
