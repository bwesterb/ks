"""Generate all cases of an unsupported outsider on two or more bases.

See 049za. The stream is for yu_double.cpp.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd,isqrt,lcm
import yu_quadrants as q
Y=q.Y
valid=[(a,b) for a,b in combinations(Y,2) if q.dot(a,b)]
def divs(n):
    assert n
    for i in range(1,isqrt(abs(n))+1):
        if n%i==0:
            yield i
            if i*i<abs(n):
                yield abs(n)//i

def trim(a):
    while a and not a[-1]: a=a[:-1]
    return tuple(a)

def intpoly(a):
    a=trim(a)
    if not a:return a
    l=lcm(*(x.denominator for x in a))
    b=tuple(int(x*l) for x in a)
    g=gcd(*b)*(1 if b[-1]>0 else -1)
    return tuple(x//g for x in b)

def rem(a,b):
    a=trim(a)
    while len(a)>=len(b):
        z=Q(a[-1],b[-1])
        a=trim(a[:-len(b)]+tuple(x-z*y for x,y in zip(a[-len(b):],b)))
    return a

def divide(a,b):
    z=[]
    while len(a)>=len(b):
        k=Q(a[-1],b[-1])
        z.append(k)
        a=a[:-len(b)]+tuple(x-k*y for x,y in zip(a[-len(b):],b[:-1]))
    assert not any(a)
    return intpoly(z[::-1])

def factor(f):
    # Primitive factors have constant, leading and value at 1
    # dividing the corresponding values of f. For quadratics
    # these three determine the entire polynomial.
    a=intpoly(f)
    assert a
    if len(a)<=1:return
    g=()
    if len(a)==2:
        yield a
        return
    if not a[0]:
        g=(0,1)
    else:
        for i,j,s in product(divs(a[0]),divs(a[-1]),(1,-1)):
            if not rem(a,(i*s,j)):
                g=(i*s,j)
                break
        if not g and len(a)==5:
            for i,j,s,k,t in product(divs(a[0]),divs(a[-1]),(1,-1),divs(sum(a)),(1,-1)):
                b=(s*i,t*k-s*i-j,j)
                if not rem(a,b):
                    g=b
                    break
    if not g:
        yield a
        return
    yield from factor(g)
    yield from factor(divide(a,g))

def real(f):
    # Sturm chain at minus and plus infinity for an irreducible f.
    chain=[f,tuple(i*v for i,v in enumerate(f)if i)]
    while len(chain[-1])>1:
        chain.append(tuple(-x for x in rem(*chain[-2:])))
    def count(side):
        signs=[p[-1]*side**(len(p)-1)>0 for p in chain]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return count(-1)-count(1)

def derive(p,q0,r,s):
    a=q.y.cross(p,q0);b=q.y.cross(p,a)
    z=q.y.cross(q0,a);w=q.y.cross(q0,b)
    # x(t)=cross(t a+b, t z+w)
    T=(q.y.cross(b,w),tuple(u+v for u,v in zip(q.y.cross(a,w),q.y.cross(b,z))),q.y.cross(a,z))
    f=[0]*5
    for i,x in enumerate(T):
        for j,y in enumerate(T):
            f[i+j]+=q.dot(r,s)*q.dot(x,y)-q.dot(r,x)*q.dot(s,y)
    assert any(f)
    for h in set(factor(f)):
        if real(h):yield h,T

def orbits():
    V={}
    for p,r in valid:
        V[tuple(sorted((q.dot(p,p),q.dot(r,r))))]=(p,r)
    return list(V.values())

def all_x():
    for p,a in orbits():
        for r,s in valid:
            if len({p,a,r,s})!=4:continue
            for f,T in derive(p,a,r,s):
                def normal(u):
                    return not rem(tuple(q.dot(v,u)for v in T),f)
                if any(normal(u) for u in Y):continue
                if any(normal(q.y.cross(u,v)) for u,v in combinations([p,a,r,s],2)):continue
                yield f,T,(p,a,r,s)

def rowbase(M):
    rows=[list(map(Q,r)) for r in M]
    t=0
    for j in range(len(rows[0])):
        for i in range(t,len(rows)):
            if rows[i][j]:
                rows[i],rows[t]=rows[t],rows[i]
                rows[t]=[u/rows[t][j] for u in rows[t]]
                for k,v in enumerate(rows):
                    if k!=t:
                        rows[k]=[x-v[j]*y for x,y in zip(v,rows[t])]
                t+=1
                break
    return tuple(tuple(r) for r in rows[:t])

def tensor(f,T):
    # Each column gives one product x_i x_j in the power basis.
    # Retain exactly the row space, which tests all quadratic identities.
    cols=[]
    for i,j in product(range(3),repeat=2):
        u=[0]*5
        for a,x in enumerate(T):
            for b,y in enumerate(T):
                u[a+b]+=x[i]*y[j]
        coeff=rem(u,f)
        cols.append(coeff+(0,)*(len(f)-1-len(coeff)))
    return rowbase(zip(*cols))

def polar(T,p,q0):
    return tuple(sum(r[3*i+j]*p[i]*q0[j] for i,j in product(range(3),repeat=2))for r in T)

def frames(A):
    for p,r in valid:
        if polar(A,p,r)==tuple(q.dot(p,r)*(u[0]+u[4]+u[8])for u in A):
            yield Y.index(p),Y.index(r)

def symmetries(A):
    for perm,s in product(permutations(range(3)),product([1,-1],repeat=2)):
        t=(1,*s)
        yield rowbase([tuple(t[i]*t[j]*u[3*perm[i]+perm[j]]for i,j in product(range(3),repeat=2))for u in A])

def cases():
    done=set()
    trials=list(all_x())
    assert sorted(len(f)-1 for f,T,P in trials)==[3]*52+[4]*3
    for f,T,labels in trials:
        assert len(rowbase(T))==3
        A=tensor(f,T)
        if A in done: continue
        done.update(symmetries(A))
        for p in Y:
            K=tuple(q.y.cross(p,r)for r in T)
            U=tensor(f,K)
            if len(U)!=3:
                assert len(U)==2
                assert all(3*z[4]==z[0]+z[1] for z in U)
                # Ratio u1/u2 obeys w^2+w-3 = 0 for u=(u1,u2,u2).
                assert all(z[4]==z[5]==z[8] for z in U)
        B=tuple(frames(A))
        assert len({i for pair in B for i in pair})==2*len(B)
        assert len(A)==len(f)-1
        if len(A)==4:
            assert f==(1,-3,1,-3,1) and T==((3,0,3),(-3,3,3),(3,3,0))
        else:
            assert real(f)==1
        yield A,B

def emit():
    Qs=list(q.seeds(Y))
    assert len(Qs)==12
    for p in Y:print(*p)
    print(*(q.mask(S)for S in Qs))
    out=list(cases())
    assert len(out)==10
    assert sum(len(A)==4 for A,B in out)==1
    assert sorted(len(B) for A,B in out)==[2]*9+[3]
    for A,B in out:
        print(len(A),len(B))
        for u in A:
            m=lcm(*(x.denominator for x in u))
            print(*(int(x*m)for x in u))
        for a,b in B: print(a,b)

if __name__=="__main__":
    emit()
