from fractions import Fraction as F
from math import *
def qtrue(t):
    c=sqrt(t); return 1-(4*c/pi)*acos(c/sqrt(1-c*c))-(2/pi)*atan(c*c/sqrt(1-2*c*c))
def setup(rho,N,D=100000):
    t=1/(2*(1+rho*rho)); tau=2*t; d=1-tau
    kap=(1-sqrt(1-float(d)**2))/float(d)
    kappa=F(ceil(kap*10**7),10**7)
    assert d-2*kappa+d*kappa**2<=0
    c=2-d*kappa
    zs=[rho*F(i,N) for i in range(N+1)]
    hs=[F(ceil(D/sqrt(1+float(a)**2)),D) for a in zs[:-1]]
    x=0
    for i in range(N):
        a,b,h=zs[i],zs[i+1],hs[i]
        assert h*h*(1+a*a)>=1
        x+=2*h**3/(3*c)*(d*(b-a)-tau*(b**3-a**3)/3)
    return t,kappa,zs,hs,x
def K(T,t,x):
    c=sqrt(float(t)); c_hi=F(ceil(c*10**7),10**7); assert c_hi**2>=t
    PI=F(31415,10000)
    # T*(4pi/3 (3c-2)+24x)+K*8x<4pi/3
    rhs=F(4,3)*PI*(1-T*(3*c_hi-2))-24*T*x
    return rhs/(8*x), c_hi
if __name__=="__main__":
    for T in range(10,18):
        bt=max(((1-T*(3*sqrt(t)-2+3*qtrue(t)))/qtrue(t),t) for t in [0.44+i*0.0002 for i in range(290)])
        best=None
        for q in range(2,41):
            for p in range(1,q):
                rho=F(p,q)
                t=1/(2*(1+rho*rho))
                if not (0.445<t<0.4995): continue
                tt,kappa,zs,hs,x=setup(rho,12)
                k,_=K(T,t,x)
                if best is None or k>best[0]: best=(k,rho)
        print(T,'true K %.3f at t=%.4f'%bt,'zone12 K %.3f'%float(best[0]),'rho',best[1],'t %.5f'%float(1/(2*(1+best[1]**2))))
        for N in (4,6,8,12,16,24):
            tt,kappa,zs,hs,x=setup(best[1],N); print('    N',N,'%.3f'%float(K(T,tt,x)[0]))
