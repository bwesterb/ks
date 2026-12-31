"""056bp29. Read eight_replacements and check the two rigid realizations."""
from collections import Counter,defaultdict
from itertools import combinations,permutations
from math import gcd
import sys

PATTERNS=[
    '-00012120-01001200-11212012-22020100-.110121.-12011220-.012122.-',
    '-00100220-12012201-21100001-21020010-.120112.-00011122-.001102.-',
]
PAIRS=list(combinations(range(8),2))


def canonical(S,Z):
    free=sorted(set(range(8))-set(sum(Z,())))

    def form(p):
        chars=[]
        for i in p:
            labels={'-':'-','.':'.'}
            for j in p:
                term=S.get((i,j),'-' if i==j else '.')
                chars.append(labels.setdefault(term,str(len(labels)-2)))
        return ''.join(chars)

    return min(form(p+q+r) for p in permutations(free) for x,y in permutations(Z)
               for q in permutations(x) for r in permutations(y))


def classify(source):
    signatures=Counter()
    duplicate=Counter()
    graphs=defaultdict(set)
    for line in source:
        values=list(map(int,line.split()))
        assert len(values)==28
        M=dict(zip(PAIRS,values))
        S={}
        Z=[]
        common=[]
        for (i,j),m in M.items():
            assert 0<=m<624
            if m<288:
                S[i,j],S[j,i]=divmod(m//32,3)
            else:
                Z.append((i,j))
                if m<432:
                    u,v=divmod((m-288)//16,3)
                    common.append((i,j,u,v))
        assert len(Z)==2 and len(set(sum(Z,())))==4
        assert {j for i,j in Z}=={6,7}
        source_key=tuple(M[i,j] for i,j in combinations(range(6),2))
        graphs[source_key].add(tuple(sorted(i for i,j in Z)))
        counts=[]
        for i,j,u,v in common:
            counts.append(sum(S[i,k]==u and S[j,k]==v and S[k,i]==S[k,j]
                              for k in range(8) if k not in (i,j)))
        duplicate[tuple(sorted(counts))]+=1
        if not common:
            signatures[canonical(S,Z)]+=1
    assert duplicate=={():8,(2,):4,(3,):4,(4,):12,(3,3):4}
    assert signatures=={s:4 for s in PATTERNS}
    sizes=Counter(map(len,graphs.values()))
    assert sizes=={1:14,2:4,3:3}
    for graph in graphs.values():
        for t in combinations(range(6),3):
            assert not set(combinations(t,2))<=graph
    print('shared target counts',sorted(duplicate.items()))
    print('source graph sizes',sorted(sizes.items()))


def primitive(p):
    d=gcd(*p)
    assert d
    if next(x for x in p if x)<0:
        d=-d
    return tuple(x//d for x in p)


def normal(G,p,q):
    return primitive(tuple(G[i-2]*G[i-1]*(p[i-2]*q[i-1]-p[i-1]*q[i-2])
                           for i in range(3)))


def dot(G,p,q):
    return sum(a*b*c for a,b,c in zip(p,q,G))


def geometry(which):
    code=PATTERNS[which]
    S=[code[8*i:8*i+8] for i in range(8)]
    tri=[(i,j,k) for i,j,k in combinations(range(8),3)
         if S[i][j]==S[i][k] and S[j][i]==S[j][k] and S[k][i]==S[k][j]]
    centre=next(iter(set.intersection(*map(set,tri))))
    assert len(tri)==3 and centre==(2 if which==0 else 1)
    G=(1,2,2) if which==0 else (2,2,1)
    R=[None]*24
    axes=[(1,0,0),(0,1,0),(0,0,1)]
    for i in range(3):
        R[3*centre+i]=axes[i]
    for tr in tri:
        a,b=sorted(set(tr)-{centre})
        k=int(S[centre][a])
        p=tuple(1-x for x in axes[k])
        R[3*a+int(S[a][centre])]=p
        R[3*b+int(S[b][centre])]=normal(G,axes[k],p)
    d=6+which
    R[3*d+int(S[d][centre])]=(-1,0,2) if not which else (1,-3,0)
    E={q for q in combinations(range(24),2) if q[0]//3==q[1]//3}
    E|={(3*i+int(S[i][j]),3*j+int(S[j][i])) for i,j in PAIRS if S[i][j]!='.'}
    while None in R:
        changed=False
        for i,r in enumerate(R):
            if r is not None:
                continue
            known=[x for j,x in enumerate(R) if x and tuple(sorted((i,j))) in E]
            if len(known)>=2:
                R[i]=normal(G,*known[:2])
                changed=True
        assert changed
    R=list(map(primitive,R))
    assert len(set(R))==24 and len(E)==50
    assert E=={(i,j) for i,j in combinations(range(24),2) if not dot(G,R[i],R[j])}
    return G,R


def extra(which):
    G,R=geometry(which)

    def support(p):
        return tuple(i for i,t in enumerate(R) if not dot(G,t,p))

    P={support(p):p for x,y in combinations(R,2) for p in [normal(G,x,y)]}
    own={support(p):i for i,p in enumerate(R)}
    assert len(own)==24
    one=max(len(t) for t in P if t not in own)
    seen=set()
    stats=Counter()
    for p in P.values():
        for q in R:
            if q==p:
                continue
            w=normal(G,p,q)
            f=tuple(sorted((p,w,normal(G,p,w))))
            if f in seen:
                continue
            seen.add(f)
            same={own[support(x)]//3 for x in f if x in R}
            if len(same)==1 and all(x in R for x in f):
                continue
            pairs=[(a,b) for a in f for b in support(a) if b//3 not in same]
            new=sum(a not in R for a,b in pairs)
            stats[len(pairs),new]+=1
    assert one<=4 and max(k for _,k in stats)==5
    assert stats[5,5]==(5,8)[which]
    print('case',which+1,'normals',len(P),'one slot',one,'all contacts',max(stats)[0],
          'five new',stats[5,5])


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    classify(sys.stdin)
    for which in range(2):
        extra(which)
