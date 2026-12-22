# Monte Carlo check of poly.py for k = 3, 6, 9: region = positive octant, and for each cap the point is beyond at least one tangent line
import math, random
random.seed(5); c=1/math.sqrt(2)
def normal(j,phi):
    v=[0,0,0]; v[j]=1; v[(j+1)%3]=-math.cos(phi); v[(j+2)%3]=-math.sin(phi); return v
for name,ph in (("k=3",[45]),("k=6",[30,60]),("k=9",[22.5,45,67.5])):
    ns=[[normal(j,math.radians(p)) for p in ph] for j in range(3)]
    n=0;inP=0;hit=0;bad=0;M=2000000
    for _ in range(M):
        while True:
            x,y,z=random.random(),random.random(),random.random(); r=x*x+y*y+z*z
            if 0<r<=1: break
        r=math.sqrt(r); u=(x/r,y/r,z/r)
        p = max(u)<=c
        inP+=p
        h = all(any(u[0]*a[0]+u[1]*a[1]+u[2]*a[2]<=0 for a in nj) for nj in ns)
        hit+=h
        if h and not p: bad+=1
    oct=4*math.pi/8
    print(name,"area P %.4f  polygon %.4f  polygon points outside P: %d"%(inP/M*oct,hit/M*oct,bad))
