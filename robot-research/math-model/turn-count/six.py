"""Directed moment estimates for the degree-six inequality of 057za."""
from math import comb, factorial, isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, cos, interval, pi, sin, sqrt

n=1024
fine=4*n
scale=10**9
modes=(0,2,4,6)
one=interval(1)
quarter=pi/2
pitch=quarter/n
step=quarter/(2*fine)

def primitive(m):
    # Coefficients of an antiderivative of the normalised associated
    # Legendre polynomial, monomial order from constant through t^7.
    coef=[-5,0,105,0,-315,0,231]
    out=[0]*8
    for i in range(m,7):
        a=coef[i]*factorial(i)//factorial(i-m)
        for j in range(m//2+1):
            out[i-m+2*j+1]+=a*comb(m//2,j)*(-1)**j
    z=sqrt(one*(1+(m!=0))*factorial(6-m)/factorial(6+m))/16
    return [out[i]*z/max(1,i) for i in range(8)]

def cosine_table():
    r=step/2
    c,s=cos(r),sin(r)
    x,y=one,interval(0)
    A=[]
    for j in range(4*fine):
        A.append(x)
        x,y=x*c-y*s,y*c+x*s
    assert x.lo<=0<=x.hi
    A.append(interval(0))
    return A

C=cosine_table()
def co(i):
    i=i%(16*fine)
    if i>8*fine:i=16*fine-i
    return C[i] if i<=4*fine else -C[8*fine-i]

def si(i):
    return co(4*fine-i)

def rounded(v,err):
    out=(v.hi+v.lo)*scale//(2*S)
    assert (out-err)*S<=v.lo*scale<=v.hi*scale<=(out+err)*S
    return out

def samples():
    # Integrate each half gap by composite midpoints. The endpoint
    # phase is factored out using cosine and sine addition.
    a=1/sqrt(2)
    powers=[a**i for i in range(8)]
    poly=[primitive(m) for m in modes]
    acc=[interval(0)]*4
    bcc=acc[:]
    total=interval(0)
    out=[(0,0,0,0,0)]
    error=(32*step**2/48).hi
    pad=I(-error,error)
    for j in range(fine):
        i=2*j+1
        b=co(i)/sqrt(1+co(i)**2)
        u=[interval(0)]
        z=one
        for k in range(1,8):
            z*=b
            u.append(z-powers[k])
        total+=u[1]
        for k,m in enumerate(modes):
            v=sum((poly[k][t]*u[t] for t in range(m%2+1,8,2)))
            acc[k]+=v*co(i*m)
            bcc[k]+=v*si(i*m)
        if (j+1)%(fine//n)==0:
            end=2*j+2
            values=[total]+[acc[k]*co(end*m)+bcc[k]*si(end*m) for k,m in enumerate(modes)]
            out.append(tuple(rounded(v/(2*fine)+pad,27) for v in values))
    assert len(out)==n+1
    return out

def table():
    values=samples()
    phases=[]
    for i in range(2*n+1):
        p=i*2*(fine//n)
        phases.append(tuple(rounded(v,1) for m in modes[1:] for v in (co(m*p),si(m*p))))
    def gap(i,j):
        a,b,c,d,e=values[j-i]
        x,y,u,v,z,w=phases[i+j]
        return (a,b,c*x//scale,c*y//scale,d*u//scale,d*v//scale,e*z//scale,e*w//scale)
    return gap

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def check():
    gap=table()
    head=[gap(0,i) for i in range(n+1)]
    tail=[gap(i,n) for i in range(n+1)]
    ideal=add(head[n//2],tail[n//2])
    full=head[-1]
    # At most 30 units per component per gap. For raw mass use
    # four gaps, for the seven-dimensional norm at most five.
    def deviation(z):
        d=sum((z[i]-ideal[i])**2 for i in range(1,8))
        return z[0]-full[0]+isqrt(d)+1+530
    empty=deviation(full)
    unlimited=deviation((0,)*8)
    single=max(deviation(add(a,b)) for a,b in zip(head,tail))
    double=0
    for i in range(n+1):
        for j in range(i,n+1):
            double=max(double,deviation(add(add(head[i],gap(i,j)),tail[j])))
    print('grid upper',empty,single,double,unlimited)
    correction=5_000
    assert (pitch**2).hi*scale < S*correction
    for k,v in enumerate((empty,single+correction,double+correction,unlimited)):
        assert v <= 1000*(16365+2250*(k-1))
    v0=I((ideal[1]-full[1]-90)*S//scale,(ideal[1]-full[1]+90)*S//scale)
    v4=I((ideal[4]-full[4]-90)*S//scale,(ideal[4]-full[4]+90)*S//scale)
    coef=6*(v0*3/8+2*primitive(4)[1]*v4)/sqrt(9*one/8)
    print('coefficient at least',coef.lo*scale//S,'units')
    assert coef.lo*10**6>=42150*S
    assert (66*16365+10*2250-10**6)**2<6*42150**2

def grid():
    import turn_samples as t
    t.N = 2048
    t.step = pi/(4*t.N)
    c,f,_,x=t.samples()
    assert 113*pi.hi<355*S
    assert (t.step**2).hi*t.Q < 20*S
    print(t.N,t.Q)
    for i in range(2*t.N+1):
        s,co = c[8*t.N-4*i],c[4*i]
        a=c[8*t.N-2*i]/c[2*i]
        assert min(s.lo,co.lo,a.lo,x[i].lo)>=0
        assert x[i].hi<=S
        print(t.lower(s),t.upper(s),t.lower(co),t.upper(co),t.lower(a),t.upper(a),
              t.lower(x[i]),t.upper(x[i]),t.upper(f[i]+f[2*t.N-i]-one/3),t.upper(f[i]))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    if sys.argv[1:]==['--grid']:grid()
    else:check()
