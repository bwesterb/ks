"""Centre refinements of 026e. Standard Python 3."""
from itertools import combinations, combinations_with_replacement
from check import A,B,C,D,UNIT,table,report
from check_upper import U
from check_33 import K,EPS,P,projections,loss,single

D55=51400

def two_centres(n):
    assert n%4==0
    base=[x[0] for x in table(n,1000,1000)]
    base=[max(base[k],base[k-n]) for k in range(2*n)]
    h=[[x[1] for x in table(n,r,s)] for r,s in
       [(1000,1000),(1000,1037),(1000,1055),(1037,1000)]]
    def best(V,win):
        # The mate-pair envelope is periodic modulo pi/2.
        return max(sum(max(0,V[k-2*i]-win[k]) for k in range(2*n))
                   for i in range(n//2))
    ans=[0,0,0]
    for d in range(n//4+1):
        win=[min(base[k],base[k-2*d]) for k in range(2*n)]
        a,b,c,f=[best(t,win) for t in h]
        for j,z in enumerate([2*b,a+c,c+f]):
            ans[j]=max(ans[j],z)
    for name,val,cap in zip(['two','two-single','mixed'],ans,[386000,408800,453000]):
        report(name,n,val,1,cap)

def quarter(n,strong,count,multi,cap):
    hs=table(n,strong,1000)
    ho=table(n,1000,1000)
    m=[max(ho[k][0],ho[k-n][0]) for k in range(2*n)]
    def event(i,H):
        return [max(0,H[k-2*i][1]-m[k]) for k in range(2*n)]
    xs=[event(i,hs) for i in range(n//2+1)]
    ys=[event(i,ho) for i in range(n//2+1)]
    if multi==1:
        upper=max(sum(x) for x in xs)
    elif multi==2:
        upper=max(sum(max(a,b) for a,b in zip(x,y))
                  for x in xs for y in (xs if count==2 else ys))
    else:
        upper=max(sum(max(a,b,c) for a,b,c in zip(x,y,z))
                  for x in xs for y in ys for z in ys)
    report('private',n,upper,0,cap)

def verify(tag,skip,t):
    # Same intervals and argument order as check_33.py.
    stack=[(0,0,P)]
    visited=0
    while stack:
        x,y,h=stack.pop()
        visited+=1
        a=projections(tag,(x,x+h),(y,y+h))
        if not a:
            continue
        if sum(1000*loss(s) for j,s in enumerate(a) if j not in skip)>=t*P*P:
            continue
        assert h>=2
        h//=2
        for u in (x,x+h):
            for v in (y,y+h):
                stack.append((u,v,h))
    print(tag,skip,t,visited)

def centre_cost(m,near):
    # Charge at the centre, including surcharges at private neighbours.
    if m==3 and all(j==2 for j in near):
        return C+(3-len(near))*D
    if m==2 and not near:
        return 386000+2*D
    if m==2 and near==[3]:
        return 453000+D55
    if m==2 and near==[2]:
        return 408800+D55
    return U[m]

def profiles(E):
    results={}
    for m in combinations_with_replacement(range(5),4):
        for mask in range(64):
            pairs=[p for e,p in enumerate(combinations(range(4),2)) if mask>>e&1]
            near=[[m[v] for edge in pairs if i in edge for v in edge if i!=v]
                  for i in range(4)]
            k=[d+len(ns) for d,ns in zip(m,near)]
            if any(len(ns)>d for d,ns in zip(m,near)) or max(k)>4:
                continue
            if any(k[i]+k[j]>7 for i,j in pairs):
                continue
            if any(sum(w in pair for pair in pairs)>2 for w in range(4)):
                continue
            if any(sum(i in tri and j in tri for i,j in pairs)==3
                   for tri in combinations(range(4),3)):
                continue
            if len(pairs)>=4:
                continue
            cost=sum(centre_cost(d,ns) for d,ns in zip(m,near))
            cost+=50*A+(2*E-sum(m)-50)*B-m.count(4)*(A-B)
            if cost>=UNIT:
                tag=(''.join(map(str,m)),len(pairs))
                results[tag]=max(results.get(tag,0),cost-UNIT)
    return results

expected={
    34:{'2233':(0,0,7560),'2333':(35640,51560),'3333':(95560,),'3334':(21652,)},
    35:{'2233':(28200,44120,60040),'2333':(88120,104040),'2334':(14212,30132),
        '3333':(148040,),'3334':(74132,),'3344':(224,)},
    36:{'2223':(20760,36680,48440),'2233':(80680,96600,112520),
        '2234':(6772,22692),'2333':(140600,156520),'2334':(66692,82612),
        '2344':(0,8704),'3333':(200520,),'3334':(126612,),'3344':(52704,)}
}

def final_counts():
    for E,records in expected.items():
        z=profiles(E)
        assert z=={(s,b):v for s,row in records.items() for b,v in enumerate(row) if v},z
        print(E,'centre profiles checked')
    for p in range(7):
        for d in range(3,6):
            for l in range(4):
                if d+2*l+p<13:
                    continue
                assert max(155*d+177*l+3*p-831,332*l+158*p-1296)>=83
    for R,excess in [(284,7560),(482,22692),(565,30132)]:
        assert K*R>1000*(excess+62*EPS)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    two_centres(320)
    quarter(640,1055,1,1,A+D55)
    quarter(176,1055,1,2,A+B+D55)
    quarter(64,1037,2,2,A+B+2*D)
    quarter(64,1037,1,3,A+2*B+D)
    single(2048,1055,1000,A+D55)
    verify('arrow2',[2,3],332)
    verify('arrow2',[0,1],75)
    verify('three',[0,2,5],250)
    verify('three',[1,3,4],250)
    final_counts()
