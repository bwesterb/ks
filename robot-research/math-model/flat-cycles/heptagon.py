"""Crossings for seven bases meeting in a cycle and five loose bases."""
import itertools as it
import sys
from ring_angle import surviving, b

def setup():
    adj=[set() for _ in range(14)]
    base=[(i,(i+1)%7,7+i) for i in range(7)]
    for q in base:
        for x,y in it.permutations(q,2):adj[x].add(y)
    def far(x,y):
        return y not in adj[x] and not any(adj[z]&adj[y] for z in adj[x])
    edges=[(x,y) for x,y in it.combinations(range(14),2) if far(x,y)]
    assert edges==[(0,10),(1,11),(2,12),(3,13),(4,7),(5,8),(6,9),
                   (7,10),(7,11),(8,11),(8,12),(9,12),(9,13),(10,13)]
    def walk(j=0,mask=0):
        yield mask
        for p,(x,y) in enumerate(edges[j:],j):
            if not far(x,y):continue
            adj[x].add(y);adj[y].add(x)
            yield from walk(p+1,mask+(1<<p))
            adj[x].remove(y);adj[y].remove(x)
    perms=[]
    for i in range(7):
        for d in (1,-1):
            t=tuple((i+d*j)%7 for j in range(7))+tuple(7+(i+d*j-(d<0))%7 for j in range(7))
            e=tuple(edges.index(tuple(sorted((t[x],t[y])))) for x,y in edges)
            perms.append((t,e))
    choices=[set()]
    for q in base:choices=[w|{x} for w in choices for x in q if not w&adj[x]]
    assert len(choices)==29
    return base,edges,list(walk()),perms,choices

def profiles():
    h=list(b.family(29))[16]
    assert b.data(h)==(((),)*5+((11,11),)*7,(11,)*7,1)
    for shared,H,D,*_ in surviving(17):
        assert H in (0,1)
        M=sum(shared)
        for t in sorted(set(it.permutations(shared))):
            cost=sum(b.price(11,k) for k in t)
            d=50-M
            u=b.A*d-129284*H+cost-b.UNIT
            v=25*145450*d-63500*H+17*cost+8*(446582*M+122963*14)+25*48530-25*b.UNIT
            if u<0 or v<0:continue
            for dl in range(D+1):
                m=D-dl
                k=((),)*5
                if u<b.savings(k,0,3)[dl]+m*132027:continue
                if v<17*(b.savings(k,1,3)[dl]+m*156031):continue
                for cut in it.combinations(range(7),m):
                    for high in range(-1,7 if H else 0):
                        if high in cut:continue
                        a=t+tuple(2-(i in cut)+(i==high) for i in range(7))
                        yield a,H-(high>=0)


def rows():
    degrees=list(profiles())
    print('degrees',len(degrees),file=sys.stderr)
    base,edges,types,perms,choices=setup()
    print('labelled internal graphs',len(types),file=sys.stderr)
    for code in types:
        aut=[]
        for t,e in perms:
            r=sum((code>>z&1)<<j for j,z in enumerate(e))
            if r<code: break
            if r==code:aut.append(t)
        else:
            f=[v for j,v in enumerate(edges) if code>>j&1]
            inner=tuple(sum(i in a for a in f) for i in range(14))
            select=[S for S in choices if not any(set(e)<=S for e in f)]
            for d,H in degrees:
                cap=tuple(x-y for x,y in zip(d,inner))
                if min(cap)<0 or any(tuple(d[i] for i in a)<d for a in aut[1:]):continue
                if any(sum(cap[i] for i in S)<3 or sum(cap[i]>0 for i in S)<2 for S in select):continue
                loose=25-len(f)-sum(cap)
                if not 0<=loose<=10:continue
                yield code,H,loose,cap

if __name__=='__main__':
    assert __debug__
    data=sorted(rows())
    print('capacity rows',len(data),file=sys.stderr)
    print(len(data))
    for c,h,u,t in data:print(c,h,u,*t)
