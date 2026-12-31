"""057zzx. Generate the bases when a colouring selects just five rays.
Run without arguments and pipe the rows to five_selected.cpp.
"""
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement
from itertools import permutations, product
import sys

P=range(5)
arc=list(choose(P,2))
tri=list(choose(P,3))
G=list(permutations(P))

# The 20 omitted rays have total multiplicity 2t. A triple block
# spends two repeated slots and consumes three pairs of P.
def base_assign(t):
    target=2*t-20
    seen=set()
    for c in range(3):
        for triples in choose(tri,c):
            if c==2 and len(set(triples[0])&set(triples[1]))>1:continue
            pairs=[e for e in arc if not any(set(e)<=set(h) for h in triples)]
            n=target-2*c
            if n<0 or n>len(pairs):continue
            for solid in choose(pairs,n):
                tab=tuple(sorted(triples+solid))
                if tab in seen:continue
                aut=[]
                for p in G:
                    q=tuple(tuple(sorted(p[i] for i in D)) for D in tab)
                    label=tuple(sorted(q))
                    if tab==label:aut.append((p,tuple(label.index(x) for x in q)))
                    seen.add(label)
                yield tab,aut


# All matchings, including the empty matching.
@lru_cache(None)
def options(seq):
    if not seq:return ((),)
    h,r=seq[0],seq[1:]
    out=list(options(r))
    for k,i in enumerate(r):
        out.extend(((h,i),)+t for t in options(r[:k]+r[k+1:]))
    return tuple(out)


def induced(x,p,r):
    m=[None]*5
    for i,(l,a) in enumerate(x):
        m[p[i]]=(tuple(sorted((min(r[b],r[c]),max(r[b],r[c])) for b,c in l)),a)
    return tuple(m)


def generate(t,tab,aut):
    m=len(tab)
    sides=[tuple(j for j,D in enumerate(tab) if i in D) for i in P]
    need=m+t-20
    if sum(len(s)//2 for s in sides)<need:return
    domains=[options(s) for s in sides]
    spare=10-sum(len(e)*(len(e)-1)//2 for e in tab)
    for matches in product(*domains):
        d=sum(map(len,matches))
        if d<need:continue
        loss=tuple(0 if matches[i] else 1+int(not sides[i]) for i in P)
        if sum(loss)-max(loss)>spare:continue
        # For a right angle j,i,k the overlap of j,k is strictly
        # smaller in absolute value than each overlap with i.
        rel=[0]*10
        active=0
        for i,u in enumerate(matches):
            for a,b in u:
                D,E=tab[a],tab[b]
                for j in D:
                    if i==j:continue
                    for k in E:
                        if i==k:continue
                        x=arc.index((min(j,k),max(j,k)))
                        rel[x]|=1<<arc.index((min(i,j),max(i,j)))|1<<arc.index((min(i,k),max(i,k)))
                        active|=1<<x
        while active:
            low=0
            for i,z in enumerate(rel):
                if not(z&active):low|=1<<i
            if not (low&active):break
            active&=~low
        if active:continue
        basics=[]
        r=5+m
        for i,u in enumerate(matches):
            un=set(sides[i])
            for a,b in u:
                basics.append((i,a+5,b+5))
                un-={a,b}
            for a in sorted(un):
                basics.append((i,a+5,r));r+=1
        g=[0]*25
        for b in basics:
            for i,j in choose(b,2):
                g[i]|=1<<j;g[j]|=1<<i
        if any((g[i]&g[j]).bit_count()>1 for i,j in choose(range(5+m),2)):continue
        for add in combinations_with_replacement(P,d-need):
            x=tuple((matches[i],add.count(i)) for i in P)
            if any(not sides[i] and not x[i][1] for i in P):continue
            # Compare the five lists of paired blocks and the
            # counts of all-private wings. Then choose the fifth ray.
            reps=list(P)
            for p,l in aut:
                q=induced(x,p,l)
                if q<x:break
                if q==x:
                    reps=[i for i in reps if i<=p[i]]
            else:
                h=g.copy()
                for j,i in enumerate(add):
                    a,b=r+2*j,r+2*j+1
                    h[i]|=1<<a|1<<b;h[a]|=1<<i|1<<b;h[b]|=1<<i|1<<a
                assert r+2*len(add)==25
                if t==10 and any(h[i].bit_count()!=4 for i in P):continue
                for e in reps:
                    if sum(loss)-loss[e]<=spare: yield 31^(1<<e),h


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for t in range(10,16):
        s=n=0
        for tab,aut in base_assign(t):
            s+=1
            for f,g in generate(t,tab,aut):
                print(f,*g)
                n+=1
        print(t,'tables',s,'patterns',n,file=sys.stderr,flush=True)
