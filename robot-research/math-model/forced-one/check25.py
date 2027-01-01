"""Enumerate the colourings of the 25-ray example using integer dot products."""
from itertools import combinations
from pathlib import Path

def counts(path):
    rays=[tuple(map(int,t.split())) for t in path.read_text().splitlines() if t.strip() and not t.startswith('#')]
    assert len(set(rays))==len(rays)==25
    def dot(x,y):
        return sum(a*b for a,b in zip(rays[x],rays[y],strict=True))
    n=len(rays)
    assert all(dot(x,x)*dot(y,y)>dot(x,y)**2 for x,y in combinations(range(n),2))
    nbr=[{y for y in range(n)if not dot(x,y)} for x in range(n)]
    bases=[set(t)for t in combinations(range(n),3)if all(y in nbr[x] for x,y in combinations(t,2))]
    assert set.union(*bases)==set(range(n))
    def solve(s):
        for b in bases:
            if b.isdisjoint(s):
                for x in b:
                    if nbr[x].isdisjoint(s):
                        yield from solve(s|{x})
                return
        yield s
    ans=list(solve(set()))
    assert sum(map(len,nbr))//2 == 54 and len(bases)==14
    assert len(ans)==8 and set.intersection(*ans)=={rays.index((1,0,0))}
    print('pairs',sum(map(len,nbr))//2,'bases',len(bases),'colourings',len(ans))
    print('forced to one',[rays[i]for i in set.intersection(*ans)])
    print('forced to zero',[rays[i]for i in set(range(n))-set.union(*ans)])

if __name__=='__main__':
    counts(Path(__file__).resolve().parents[2]/'experiments'/'forced-rays'/'always-1-on-25.txt')
