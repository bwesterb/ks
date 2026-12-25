# small edge cuts: for all bipartitions given by a union-of-bases side is too many; use local search: connected sides of <=8 rays, cut size
from cprop import *
from collections import Counter
def sidecuts(n,E,mx=7):
    N,T=tris(n,E);nb=[sum(1<<y for y in N[x]) for x in range(n)]
    best={};seen=set();lev={1<<i for i in range(n)}
    for k in range(1,mx+1):
        r=99;r3=0
        for s in lev:
            c=sum(bin(nb[i]&~s).count('1') for i in range(n) if s>>i&1);r=min(r,c)
        best[k]=r
        if k==mx: break
        nx=set()
        for s in lev:
            u=0
            for i in range(n):
                if s>>i&1:u|=nb[i]
            u&=~s
            while u: b=u&-u;u^=b;nx.add(s|b)
        lev=nx if len(nx)<60000 else set(list(nx)[:60000])
    return best
def feat(n,E):
    N,T=tris(n,E);k=[sum(v in t for t in T) for v in range(n)];d=[len(x) for x in N]
    P={}
    P['base with two rays of degree 3']=any(sum(d[v]==3 for v in t)>=2 for t in T)
    P['isolated base']=any(all(k[v]==1 for v in t) for t in T)
    P['leaf base (two rays in one base only)']=any(sum(k[v]==1 for v in t)==2 for t in T)
    P['pair of adjacent degree 3']=any(d[a]==3==d[b] for a,b in E)
    P['ray in 1 base']=any(x==1 for x in k)
    # lemma A: every x, every base B at x: some neighbour outside B with a base avoiding x
    bad=False
    for t in T:
        for x in t:
            if not any(any(x not in u for u in T if w in u) for w in N[x]-set(t)): bad=True
    P['violates lemma A']=bad
    P['deg4 ray']=any(x==4 for x in d);P['deg3 ray']=any(x==3 for x in d)
    P['maxk>=3']=max(k)>=3;P['maxk>=4']=max(k)>=4
    b=sidecuts(n,E,4);P['mincut side2']=b[2];P['mincut side3']=b[3];P['mincut side4']=b[4]
    return P
if __name__=='__main__':
    D='/home/claude/scm/ks/robot-research/data/'
    S=[(o,[g6(l.split()[0]) for l in open(D+o+'/candidates.g6') if l.strip()]) for o in ('order25','order26','order27')]
    R=[]
    for f in ('known.txt','real46.txt'):
        for l in open(f):
            s=l.split();x=list(map(int,s[3:]));R.append((int(s[1]),list(zip(x[::2],x[1::2]))))
    S.append(('real<=38',[r for r in R if r[0]<=38]))
    S.append(('real 45,46 sample',[r for r in R if r[0]>=45][::20]))
    for nm,G in S:
        C=Counter()
        for n,E in G:
            for a,b in feat(n,E).items(): C[a,b]+=1
        print('==',nm,len(G))
        for k in sorted(C,key=str):
            if k[1] is not False: print('  ',k,C[k])
