from itertools import permutations, product, combinations_with_replacement as cwr
from collections import Counter
import sys
TRIPLES = ('012','013','023','123')
SIGNS = (None,('01','23'),('02','13'),('03','12'))
AXES=range(1,4)
def channels(i,n):
    # Old pair records and free normal records.
    a=1 if i==1 else 2
    b=i
    for old in cwr([(p,q) for p in range(a+1) for q in range(a+1) if p+q<=a],3-i):
      for f in range(4-sum(x+y for x,y in old)):
       for free in cwr([(p,q) for p in (0,1) for q in range(1,b+1)],f):
        tags=tuple((d,j)for j,pair in enumerate(old,1)for d in (0,1)for _ in range(pair[d]))
        tags+=tuple((d,-j)for j,(d,c)in enumerate(free,1) for _ in range(c))
        if len(tags)>3:continue
        if i==1:
           z=sum(p+q for p,q in old)
           if z<29-n or f>n-27 or (f==0 and z==0):continue
        if i==3 and not tags:continue
        yield tags
def canon(a):
 old=tuple(sorted((a.count((0,k)),a.count((1,k))) for k in set(v for t,v in a if v>0)))
 free=tuple(sorted((t,a.count((t,k)))for t,k in set(a)if k<0))
 return old,free
def maps(sets,u):
 # Translation of octants by bitwise xor with u.
 group=[]
 for i,a in enumerate(sets,1):
    flip=int(str(u) not in SIGNS[i][0])
    b=tuple((t^flip,k)for t,k in a)
    if canon(a)!=canon(b):return []
    group.append([g for g in permutations(range(len(a)))if all((b[j][0],b[j][1]>0)==(a[h][0],a[h][1]>0)
          and all((b[j][1]==b[l][1])==(a[h][1]==a[g[l]][1])for l in range(j))for j,h in enumerate(g))])
 return list(product(*group))
def data(N):
  for ss in product(*(channels(i,N)for i in AXES)):
    s=tuple(map(len,ss))
    normals=tuple(k for a in ss for t,k in a)
    g=9-len(normals)
    free=sum(len(set(k for t,k in a if k<0))for a in ss)
    n=N-9-free
    p=27-sum(s)-n
    if n<15 or p<0:continue
    high=sum(a.count((t,k))+(k>0)==3 for a in ss for t,k in set(a))
    if high>2 or p<2*(2-high):continue
    # Prefer an ordinary mate joining two high stars.
    anchor=any(ss[1].count((t,k))==2 and k>0 for t,k in ss[1])
    if not anchor and 3*(1+sum(k>0 for t,k in ss[0]))<33-N:continue
    sig=tuple(canon(a) for a in ss)
    def flip(d):
      return tuple(canon(tuple((t^int(str(d) not in SIGNS[i][0]),k)for t,k in a))for i,a in enumerate(ss,1))
    if any(flip(d)<sig for d in range(1,4)):continue
    side=tuple(SIGNS[i][t]for i,a in enumerate(ss,1)for t,k in a)
    required=''.join(c for c in '0123' if any(all(c in SIGNS[i][t]for t,k in a)for i,a in enumerate(ss,1)))
    if len(required)>g:continue
    actions=[(d,maps(ss,d)) for d in range(4) if flip(d)==sig]
    for v in cwr(TRIPLES,g):
        if any(all(c in w for w in v)for c in required):continue
        keep=[]
        for d,changes in actions:
            f=tuple(i^d for i in range(4))
            new=tuple(''.join(sorted(str(f[int(c)])for c in w))for w in v)
            if tuple(sorted(new))<v:break
            if tuple(sorted(new))==v:
                keep.append((f,new,changes))
        else:
            yield n,p,s,v+side,(0,)*g+normals,keep,high
def images(words,ns,keep):
 g=ns.count(0)
 for f,new,changes in keep:
    groups=[([j for j,x in enumerate(new) if x==key],[j for j,x in enumerate(words[:g])if x==key])for key in sorted(set(new))]
    for a in product(*(permutations(dst)for src,dst in groups)):
        tau=[-1]*g
        for (src,_),dst in zip(groups,a):
            for i,j in zip(src,dst):tau[i]=j
        for b in changes:
            rho=tau.copy()
            for row in b:
                k=len(rho);rho.extend(k+x for x in row)
            assert sorted(rho)==list(range(9))
            yield f,tuple(rho)
def run(N,show):
 C=Counter()
 for n,p,s,words,ns,keep,h in data(N):
    C[h,p]+=1
    if show:
        im=list(images(words,ns,keep))
        assert im[0]==(tuple(range(4)),tuple(range(9)))
        print(*s,p,*words,*ns,len(im))
        for f,t in im:print(*f,*t)
 print(N,sum(C.values()),sorted(C.items()),file=sys.stderr)
if __name__=='__main__':run(int(sys.argv[1]),len(sys.argv)>2)
