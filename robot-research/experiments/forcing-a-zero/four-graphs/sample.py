# own check: build each chart from the hand formulas; all right angles but the last hold, the last one never changes sign / never vanishes
import numpy as np
L=[l.split() for l in open('graphs.txt') if l.strip()]
r=np.random.default_rng(5); N=400000
def par(): return r.choice([-1,1],N)*np.exp(r.normal(size=N)*r.choice([.3,1,2.5],N))
X=lambda t,s:np.stack([-t*s,t,1+0*t]); Y=lambda t,s:np.stack([-s,1+0*t,-t*(1+s*s)]); U=lambda s:np.stack([1+0*s,s,0*s])
def n(v): return v/np.linalg.norm(v,axis=0)
x=lambda a,b:n(np.cross(a,b,axis=0))
def g1():
    t,p,s=par(),par(),par(); q=-(1+t*t*(1+p*p))/p; z=0*t; T6=t/(1+q*q)
    V={15:U(z)*0+np.array([[0],[0],[1]]),12:U(z),13:X(t,z),14:Y(t,z),0:U(p),1:X(t,p),2:Y(t,p),6:U(q),7:X(T6,q),8:Y(T6,q),3:U(s),4:X(-1/t,s),5:Y(-1/t,s)}
    V={k:n(v) for k,v in V.items()}; V[10]=x(V[5],V[14]); V[11]=x(V[10],V[2]); V[9]=x(V[10],V[11]); return V,(7,9)
def g2():
    t,c,b=par(),par(),par(); a=-(1+c*c+t*t)/(t*t*c); z=0*t
    V={17:U(z)*0+np.array([[0],[0],[1]]),14:U(z),16:X(t,z),15:Y(t,z),6:U(a),3:X(t,a),7:Y(t,a),8:U(b),9:X(t,b),10:Y(t,b),2:U(c),1:X(-1/t,c),0:Y(-1/t,c)}
    V={k:n(v) for k,v in V.items()}; V[5]=x(V[1],V[7]); V[4]=x(V[1],V[5]); V[11]=x(V[10],V[16]); V[12]=x(V[11],V[7]); V[13]=x(V[11],V[12]); return V,(4,13)
def g3():
    t,a,b,f=par(),par(),par(),par(); z=0*t; T=t/(1+a*a)
    V={16:U(z)*0+np.array([[0],[0],[1]]),8:U(z),1:X(t,z),9:Y(t,z),4:U(a),3:X(T,a),0:Y(T,a),10:U(b),11:X(t,b),12:Y(t,b)}
    V={k:n(v) for k,v in V.items()}; V[7]=x(V[3],V[9]); V[5]=x(V[3],V[7]); V[6]=x(V[5],V[12]); V[2]=x(V[5],V[6]); V[13]=n(V[5]+f*V[7]); V[14]=x(V[13],V[2]); V[15]=x(V[13],V[14]); return V,(1,15)
def g0():
    t,a,b,f=par(),par(),par(),par(); z=0*t; T=t/(1+a*a)
    V={17:U(z)*0+np.array([[0],[0],[1]]),14:U(z),16:X(t,z),15:Y(t,z),0:U(a),2:X(T,a),1:Y(T,a),3:U(b),4:X(t,b),5:Y(t,b)}
    V={k:n(v) for k,v in V.items()}; V[13]=x(V[2],V[5]); V[8]=x(V[5],V[16]); V[10]=x(V[2],V[15]); V[6]=n(V[5]+f*V[16]); V[7]=x(V[8],V[6]); V[12]=x(V[13],V[6]); V[11]=x(V[13],V[12]); V[9]=x(V[10],V[7]); return V,(9,11)
for k,g in enumerate((g0,g1,g2,g3)):
    V,F=g(); m=int(L[k][0]); E=[tuple(map(int,e.split('-'))) for e in L[k][2:]]; assert sorted(V)==list(range(m))
    D=lambda i,j:abs((V[i]*V[j]).sum(0)); res=np.max([D(*e) for e in E if set(e)!=set(F)],0); far=np.max([D(i,j) for i in range(m) for j in range(i)],0)
    ok=(res<1e-9)&(far<1-1e-6); c=D(*F)[ok]
    print('graph',k,'samples',ok.sum(),'edge listed',tuple(sorted(F)) in E,'| smallest |cos| of the last pair %.2e'%c.min(),'| with all rays >2 degrees apart: %.4f'%D(*F)[ok&(far<np.cos(np.radians(2)))].min())
