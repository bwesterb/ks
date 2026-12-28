# does an orthonormal frame a,b,c with a.w1=b.w2=c.w3=0 exist?  brute force over the angle of a, against c12^2+c13^2+c23^2+2c12c13c23 <= 1
import numpy as np
r=np.random.default_rng(1); M=20000; W=r.normal(size=(M,3,3)); W/=np.linalg.norm(W,axis=2)[:,:,None]; w1,w2,w3=W[:,0],W[:,1],W[:,2]
p=np.cross(w1,r.normal(size=(M,3))); p/=np.linalg.norm(p,axis=1)[:,None]; q=np.cross(w1,p); t=np.linspace(0,np.pi,2001)[None,:,None]; ok=np.zeros(M,bool)
for s in range(0,M,1000):
    k=slice(s,s+1000); a=np.cos(t)*p[k][:,None]+np.sin(t)*q[k][:,None]
    b=np.cross(a,w2[k][:,None]); c=np.cross(a,b); f=(c*w3[k][:,None]).sum(2); ok[k]=(f[:,1:]*f[:,:-1]<0).any(1)
c=lambda x,y:(x*y).sum(1); A,B,C=c(w1,w2),c(w1,w3),c(w2,w3); v=A*A+B*B+C*C+2*A*B*C; th=v<=1
print('triples',M,'fit',ok.mean().round(4),'rule',th.mean().round(4),'disagree',(ok!=th).sum(),'largest |value-1| among those',abs(v-1)[ok!=th].max() if (ok!=th).any() else 0)
pos=A*B*C>0; an=np.degrees(np.arccos(abs(np.stack([A,B,C])))).sum(0); print('can be made pairwise acute:',pos.mean().round(3),'; there: rule = angles sum to 180 or more, disagreements',((an>=180)!=th)[pos].sum(),'; otherwise always fits:',th[~pos].all())
