from functools import lru_cache
from itertools import product
INF=999
@lru_cache(None)
def rank(D):
    if not D:return INF
    if 0 in D:return 0
    n=len(D)
    smaller=min(rank(tuple(sorted(D[:i]+D[i+1:]))) for i in range(n))
    if n==1:return INF
    profile={}
    for s in set(D):
        R=list(D);R.remove(s)
        # patterns of how many 1,2,3 neighbors each colour removes
        h=tuple(R.count(j) for j in (1,2,3))
        options=[]
        for a,b,c in product(*(range(k+1) for k in h)):
            d=a+b+c
            if not d:continue
            val=rank(tuple([0]*a+[1]*(h[0]-a+b)+[2]*(h[1]-b+c)+[3]*(h[2]-c)))
            if val<INF:options.append((a,b,c,val))
        best={}
        for members in product(options,repeat=s):
            if any(sum(m[i] for m in members)>h[i] for i in range(3)):continue
            deg=sum(sum(m[:3]) for m in members)
            best[deg]=min(best.get(deg,INF),deg+max(m[3] for m in members))
        profile[s]=best
    bound=INF
    for e in range(sum(D)-n+1,n*(n-1)//2+1):
        possible=[[d for d,v in profile[s].items() if v<=e] for s in D]
        if all(possible) and sum(map(min,possible))<=2*e<=sum(map(max,possible)):
            bound=e
            break
    return min(bound,smaller)

for n in [5,6]:
    D = (2,)*3+(3,)*(n-3)
    print(D,rank(D))
    assert rank(D)>=8
