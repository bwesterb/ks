# largest geodesic polygons inside one cusped piece P (t = 1/2), by Gauss-Bonnet.
# sides are tangent segments to the three caps: m_j tangents on cap j; chain around a cap has reflex vertices.
import math, itertools, random
pi=math.pi
areaP = 4*pi*(3/math.sqrt(2)-2)/8
def nrm(v):
    n=math.sqrt(sum(x*x for x in v)); return [x/n for x in v]
def normal(j,phi):
    # tangent point on the side of cap j: p = (e_j + cos(phi) e_{j+1} + sin(phi) e_{j+2})/sqrt2 ; outward normal (towards the cap)
    v=[0,0,0]; v[j]=1; v[(j+1)%3]=-math.cos(phi); v[(j+2)%3]=-math.sin(phi); return nrm(v)
def ang(a,b):
    d=sum(x*y for x,y in zip(a,b)); return math.acos(max(-1,min(1,d)))
def area(phis):
    # phis[j] = sorted list of tangent parameters on cap j (0..pi/2).  cusp between cap j (phi=pi/2) and cap j+2?  handled by geometry:
    # walking round the piece: side of cap j runs from the cusp shared with cap j+1 (phi=0: x_j = x_{j+1} = 1/2) to that with cap j+2 (phi=pi/2)
    k=sum(len(p) for p in phis); tot=0
    for j in range(3):
        p=phis[j]
        for a,b in zip(p,p[1:]): tot+=pi+ang(normal(j,a),normal(j,b))      # reflex vertex
        # convex vertex in the spike at cusp (cap j at phi=pi/2) with cap j+2 at its phi=0 end
        j2=(j+2)%3
        tot+=pi-ang(normal(j,p[-1]),normal(j2,phis[j2][0]))
    return tot-(k-2)*pi
def inside_ok(phis):  # all tangent params within (0, pi/2)
    return all(0<x<pi/2 for p in phis for x in p) and all(list(p)==sorted(p) for p in phis)
def opt(ms,tries=30):
    best=0;bp=None
    for t in range(tries):
        phis=[sorted(random.uniform(0.1,pi/2-0.1) for _ in range(m)) for m in ms]
        a=area(phis); step=0.2
        while step>1e-7:
            imp=False
            for j in range(3):
                for i in range(len(phis[j])):
                    for s in (step,-step):
                        q=[list(p) for p in phis]; q[j][i]+=s
                        if inside_ok(q):
                            b=area(q)
                            if b>a+1e-15: a=b;phis=q;imp=True
            if not imp: step/=2
        if a>best: best=a;bp=phis
    return best,bp
print("area of P = %.5f sr; sphere/area = %.2f pieces"%(areaP,4*pi/areaP))
res={}
for k in range(3,13):
    best=0
    for ms in itertools.product(range(1,k-1),repeat=3):
        if sum(ms)!=k or sorted(ms)!=list(ms): continue
        a,bp=opt(ms)
        if a>best: best=a;bm=ms;bb=bp
    res[k]=best
    print("k=%2d  a(k)=%.5f sr = %.1f%% of P   sphere/a(k) = %.2f  (T >= %.2f)  split %s  params(deg) %s"%(k,best,100*best/areaP,4*pi/best,4*pi/best/8,bm,[[round(math.degrees(x),1) for x in p] for p in bb]))
print("second differences:",[round(res[k+1]-2*res[k]+res[k-1],5) for k in range(4,12)])
for T in (10,11,12,13): print("T=%d: pieces %d, mean cell must be >= %.5f"%(T,8*T,4*pi/(8*T)))
