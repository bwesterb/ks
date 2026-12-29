"""sample.py CERTIFICATE : random positions against the certified bounds (45 seconds, needs numpy)"""
import sys,json,math,time
import numpy as np
f=sys.argv[1]; C=json.load(open(f)); r=np.random.default_rng(7)
name=f
q=r.normal(size=(1000000,3)); q/=np.linalg.norm(q,axis=1)[:,None]; Q=q[(q*q).max(1)<.5]; S=.1213203; worst=0; n=0; t0=time.time(); tot=0; best={}
while time.time()-t0<45:
    P=Q[r.integers(0,len(Q),20000)] if n%20 else Q
    for k,t in enumerate(C['terms']):
        c=np.zeros(len(P),int); i=0
        for ax,vs in t['groups']:
            s=r.uniform(0,math.pi)
            for o in range(len(vs)):
                a=s+o*math.pi/2; c|=((P[:,(ax+1)%3]*math.cos(a)+P[:,(ax+2)%3]*math.sin(a))**2>.5).astype(int)<<i; i+=1
        v=np.array(t['psi'])[c].mean()*S/C['q']; z=t['z']/(C['scale']*C['q']); n+=1; best[k]=max(best.get(k,0),v)
        if z: worst=max(worst,v/z)
        elif v>1e-9: worst=99
print(name,'positions',n,'largest integral / bound %.3f'%worst,'sum of bounds %.4f'%(sum(t['z'] for t in C['terms'])/(C['scale']*C['q'])),'sum of largest found %.3f'%sum(best.values()))
