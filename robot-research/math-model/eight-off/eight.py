"""Eight geometric bases off a frame. Generate signs before interior identifications."""
from itertools import permutations, product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import sys
TRIPLES = ('012','013','023','123')
SIGNS = (None,('01','23'),('02','13'),('03','12'))
AXES = (1,2,3)

def slots(k,cap):
    # Reuse a pair number with opposite signs for opposite members.
    # A negative number is a free normal, a positive number an old pair.
    for n in range(3):
        for tags in combinations_with_replacement([(i,r) for i in range(2)
                for r in (-2,-1,1,2) if r<=k],n):
            if any((1-j[0],j[1]) in tags for j in tags if j[1]<0):
                continue
            if any(all(r!=a for _,r in tags) and any(r==2*a for _,r in tags)
                   for a in (-1,1)):
                continue
            if n==2 and tags[0][1]==tags[1][1] and tags[0]==tags[1] and tags[0][1]>0 and cap<3:
                continue
            yield tags

@lru_cache(None)
def geometry(r):
    return [((0,)+p,tuple(i^d for i in (0,)+p))
            for p in permutations(AXES) if tuple(r[i-1] for i in p)==r for d in range(4)]

def signature(ss,pi,f):
    out=[None]*3
    for i,channel in enumerate(ss,1):
        a=[]
        for t,k in channel:
            word=SIGNS[i][t]
            a.append((0 if any(f[int(c)]==0 for c in word) else 1,int(k>0)))
        out[pi[i]-1]=(tuple(sorted(a)),len(channel)==2 and channel[0][1]==channel[1][1])
    return tuple(out)

def words(r,N):
    present=int(bool(r[2]))
    T=8+sum(r)-2*present
    D=2*sum(r)+(-3 if present else 2)
    if N-D<15:
        return
    grouped=[]
    for i,v in enumerate(r):
        k=max(0,v-present)
        groups=list(slots(k,T-10))
        if v==1 or (not present and v==T-10):
            groups=[g for g in groups if g]
        grouped.append(groups)
    seen=set()
    for ss in product(*grouped):
        s=tuple(map(len,ss))
        free=sum(len(set(k for t,k in channel if k<0)) for channel in ss)
        n=N-D-free
        p=24-sum(s)-n
        if n<15 or p<0:
            continue
        sig=signature(ss,(0,1,2,3),(0,1,2,3))
        if sig in seen:
            continue
        seen.add(sig)
        geom=[(z,signature(ss,*z)) for z in geometry(r)]
        if any(y<sig for z,y in geom):
            continue
        side=tuple(SIGNS[i][t] for i,channel in enumerate(ss,1) for t,k in channel)
        g=8-len(side)
        required=''.join(c for c in '0123' if not present or
                         any(all(c in SIGNS[i][t] for t,k in channel)
                             for i,channel in enumerate(ss,1)))
        if g<len(required):
            continue
        ns=(0,)*g+tuple(v for channel in ss for t,v in channel)
        for t in combinations_with_replacement(TRIPLES,g):
            if any(all(c in w for w in t) for c in required):
                continue
            ws=t+side
            tags=tuple((w,int(z>0)) for w,z in zip(ws,ns))
            keep=[]
            for (pi,f),y in geom:
                if y!=sig:
                    continue
                new=tuple(''.join(sorted(str(f[int(c)]) for c in w)) for w in ws)
                v=tuple(sorted(new[:g]))
                if v<t:
                    break
                if v==t:
                    tr=tuple((w,int(z>0)) for w,z in zip(new,ns))
                    keep.append((f,tr))
            else:
                yield n,p,s,ws,ns,tags,keep

def maps(tags,keep):
    got=set(tags)
    for f,tr in keep:
        assert sorted(tags)==sorted(tr)
        groups=[(tuple(j for j,x in enumerate(tr) if x==key),
                 tuple(j for j,x in enumerate(tags) if x==key))
                for key in sorted(got)]
        for a in product(*(permutations(dst) for src,dst in groups)):
            tau=[0]*8
            for (src,_),dst in zip(groups,a):
                for i,j in zip(src,dst):
                    tau[i]=j
            yield f,tuple(tau)

def emit(r,N,file):
    C=Counter()
    for n,p,s,ws,ns,tags,keep in words(r,N):
        C[n,p]+=1
        images=list(maps(tags,keep))
        assert any(z==(tuple(range(4)),tuple(range(8))) for z in images)
        print(*s,p,*ws,*ns,len(images),file=file)
        for a,b in images:
            print(*a,*b,file=file)
    print(r,N,sum(C.values()),sorted(C.items()),file=sys.stderr)

if __name__=='__main__':
    for key in sys.argv[1:]:
        r=tuple(map(int,key[:3]))
        emit(r,int(key[3:]),sys.stdout)
