"""Directed angular bound for 026, based on fixed-point samples and curvature."""
from itertools import combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, cos, sqrt, f, pi

UNIT=10**7
A=155524
B=26240
D=34160
C=438000
UP=[0,310450,469875,562925,622096]
SCALE=10**11

def response(k,n,r=1000,s=1000):
    t=r*cos(pi*k/(2*n))/s
    a=t/sqrt(1+t*t)
    return a.lo*SCALE//S,-(-a.hi*SCALE//S)

def table(n,r,s):
    entries=[response(k,n,r,s)for k in range(n+1)]
    return [entries[min(k,2*n-k)] for k in range(2*n)]

def report(name,n,samples,central,allow):
    # δ=π/n.  Error < 10/n² * (1/4 + [central]/6 + 1/24).
    upper=-(-samples*UNIT//(2*n*SCALE))
    error=-(-10*UNIT*(7+4*central)//(24*n*n))
    print(name,upper,'+',error,'<=',allow)
    assert upper+error<=allow

def private(n,double):
    # The weighted neighbour has strength 1.037 versus one for this ray.
    hs=table(n,1037,1000)
    ho=table(n,1000,1000)
    m=[max(ho[k][0],ho[k-n][0])for k in range(2*n)]
    def event(i,H):
        return [max(0,H[k-2*i][1]-m[k]) for k in range(2*n)]
    if not double:
        upper=max(sum(event(i,hs)) for i in range(n))
        report('single',n,upper,0,A+D)
    else:
        def combine(x,y):return sum(max(a,b) for a,b in zip(x,y))
        # Both blockers are in the same angular quarter.
        xs=[event(i,hs)for i in range(n//2+1)]
        ys=[event(i,ho)for i in range(n//2+1)]
        upper=max(combine(x,y) for x in xs for y in ys)
        report('double',n,upper,0,A+D+B)

def shared(n):
    assert n%4==0
    hw=[x[1] for x in table(n,1000,1037)]
    ho=[x[0] for x in table(n,1000,1000)]
    m=[max(ho[k],ho[k-n])for k in range(2*n)]
    upper=0
    for d in range(n//4+1):
        win=[min(m[k],m[k-2*d])for k in range(2*n)]*2
        # prefix sums for one blocker, with two copies of the azimuth circle
        pref=[]
        for i in range(n):
            row=[0]
            vals=hw[-2*i:]+hw[:-2*i]
            for a,b in zip(vals+vals,win):
                row.append(row[-1]+max(0,a-b))
            pref.append(row)
        # Gap from blocker i to next blocker j, divided at the midpoint.
        cost=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                b=j+n*(j<=i)
                mid=i+b
                cost[i][j]=(pref[i][mid]-pref[i][2*i]
                            +pref[j][2*b]-pref[j][mid])
        # Every triple i<j<k. Duplicates are dominated by adding blockers.
        for i in range(n-2):
            a=cost[i]
            for j in range(i+1,n-1):
                b=cost[j]
                u=a[j]
                for k in range(j+1,n):
                    c=u+b[k]+cost[k][i]
                    if c>upper:upper=c
    report('centre',n,upper,1,C)

def allowances():
    assert (2*f(pi/4)-f(pi/2)).hi*UNIT<=A*S
    assert (3*f(pi/6)-2*f(pi/4)).hi*UNIT<=B*S
    for m in range(1,5):
        val=(4+m)*f(2*pi/(4+m))-4*f(pi/2)
        assert val.hi*UNIT<=UP[m]*S

def total(p,E,k):
    w=len(p)
    n=33-2*w   # private rays
    weak=p.count(4)*(4-(11-2*w))
    z=sum(UP[m] for m in p) + 2*n*A + (2*E-sum(p)-2*n)*B
    z-=weak*(A-B)
    return z-k*(UP[3]-C-3*D)

def cases():
    for w,E in ((4,32),(5,33),(4,33)):
        rows=[]
        for p in combinations_with_replacement(range(5),w):
            k=max(0,p.count(3)-p.count(2)-p.count(1))
            rows.append((total(p,E,k),p))
        print(w,'centres,',E,'extra pairs, max',max(rows))
        left=[p for z,p in rows if z>=UNIT]
        if (w,E)==(4,33):
            assert left==[(2,3,3,3),(3,3,3,3)]
            c=total((2,3,3,3),33,3)
            print('2333 without perpendicular centres',c)
            assert c<UNIT
        else:
            assert not left

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    allowances()
    private(640,False)
    private(80,True)
    shared(224)
    cases()
