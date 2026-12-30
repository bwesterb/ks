"""Directed angular and projection checks for 026d. Standard Python 3."""
from itertools import product
from check import A, B, D, S, UNIT, SCALE, pi, cos, table, report, total

WEAK=133700       # a low private ray facing a 0.975 blocker
TWIN=213800       # two blockers in the same quarter, ratio 1/0.975
K=57500           # cost of unit squared angular defect
EPS=10            # error allowance per single end
WIN=11500         # saving from a designated pair

def single(n,r,s,cap):
    # Maximize the single-blocker charge plus K cos^2(2 beta).
    assert n%4==0
    m=[x[0] for x in table(n,1000,1000)]
    m=[max(m[k],m[k-n]) for k in range(2*n)]
    h=[x[1] for x in table(n,r,s)]
    upper=0
    for i in range(n//4+1):
        tot=sum(max(0,h[k-2*i]-m[k]) for k in range(2*n))
        c=cos(2*pi*i/n)
        d=(c*c).hi
        val=-(-(tot*UNIT*S+K*d*2*n*SCALE)//(2*n*SCALE*S))
        upper=max(upper,val)
    # The penalty has second derivative at least -8K.
    err=-(-10*(7*UNIT+24*K)//(24*n*n))
    print('single',r,s,upper,'+',err,'<=',cap+EPS)
    assert upper+err<=cap+EPS

def twin(n):
    assert n%4==0
    h=[x[1] for x in table(n,1000,975)]
    m=[x[0] for x in table(n,1000,1000)]
    m=[max(m[k],m[k-n]) for k in range(2*n)]
    pref=[]
    for i in range(n//2+1):
        line=[0]
        for k in range(2*n):
            line.append(line[-1]+max(0,h[k-2*i]-m[k]))
        pref.append(line+[v+line[-1] for v in line[1:]])
    z=0
    for i,p in enumerate(pref):
        for j in range(i,n//2+1):
            # j dominates from the midpoint to its antipode on the
            # azimuth circle, then i dominates until the next midpoint.
            q=pref[j]
            u=i+j
            z=max(z,q[u+n]-q[u]+p[u+2*n]-p[u+n])
    report('twin',n,z,0,TWIN)
    print('twin net saving',A+B-TWIN+2*(A-WEAK))
    assert A+B-TWIN+2*(A-WEAK)>=WIN
    assert 5*WIN==K

# Endpoints of intervals are integers in units 1/P. All projection
# variables belong to [0,1]. We intersect quotients with that range.
P=1<<28

def mul(a,b):
    return a[0]*b[0]//P,-(-a[1]*b[1]//P)
def sub(a):
    return P-a[1],P-a[0]
def div(a,b):
    return (a[0]*P//b[1] if b[1] else 0,
            min(P,-(-a[1]*P//b[0])) if b[0] else P)
def loss(a):
    return max(0,2*a[0]-P,P-2*a[1])**2

# Each inner tuple lists the indices for the two ends of one WW.
# CW is never omitted. Targets are thousandths of unit defect.
PAIRS={'arrow1':[(0,1)],'arrow2':[(0,3),(1,2)],'three':[(0,1),(2,4),(3,5)]}
TARGET={'arrow1':(155,0),'arrow2':(332,158,0),'three':(332,158,0,0)}

def projections(tag,a,b):
    if tag=='arrow1':
        return [a,b,mul(sub(a),sub(b))]
    if tag=='arrow2':
        c=(max(0,P-a[1]-b[1]),P-a[0]-b[0])
        if c[1]<0:
            return []
        return [a,b,div(a,sub(b)),div(b,sub(a)),c]
    v=mul(sub(a),b)
    w=mul(sub(b),a)
    return [a,b,v,w,div(a,sub(v)),div(b,sub(w))]

def prove(tag):
    choices=[]
    for sel in product((0,1,2),repeat=len(PAIRS[tag])):
        skip=[p[c-1] for c,p in zip(sel,PAIRS[tag]) if c]
        t=TARGET[tag][len(skip)]
        if t:
            choices.append((skip,t*P*P))
    stack=[(0,0,P)]
    visited=0
    deepest=P
    while stack:
        x,y,h=stack.pop()
        visited+=1
        deepest=min(deepest,h)
        angles=projections(tag,(x,x+h),(y,y+h))
        if not angles:
            continue
        sq=[1000*loss(t) for t in angles]
        full=sum(sq)
        if all(full-sum(sq[i] for i in skip)>=goal for skip,goal in choices):
            continue
        assert h>=2,(tag,x/P,y/P)
        h//=2
        for u in (x,x+h):
            for v in (y,y+h):
                stack.append((u,v,h))
    print(tag,'boxes',visited,'finest denominator',P//deepest)

def count():
    for i in range(2):       # arrow indicator
        for r in range(4-i): # number of WW
            target=([0]*(r+1) if r+i<2 or (not i and r<3)
                    else TARGET['arrow'+str(r) if i else 'three'])
            for h,z in enumerate(target):
                for price in (177,332):
                    assert z>=price*(r-2)+332*i-174*h
    for b in range(2):
        pmax=4+b
        lower=[]
        for p in range(pmax):
            lower.append(min(max(1373-310*b-133*l-152*p,
                                 -332+332*l+158*p) for l in range(4)))
        lower.append(200*pmax)
        excess=total((3-b,3,3,3),33,4-2*b)-UNIT
        print('CC',b,'defects per thousand',lower,'excess',excess)
        assert K*min(lower) > 1000*(excess+55*EPS)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for r,s,cap in [(1000,1000,A),(1037,1000,A+D),(975,1000,WEAK)]:
        single(2048,r,s,cap)
    twin(320)
    for tag in TARGET:
        prove(tag)
    count()
