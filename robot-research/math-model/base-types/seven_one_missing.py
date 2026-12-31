"""056bp27. Exact candidate bases from 057n, with adaptive masks."""
from pathlib import Path
from itertools import combinations,product
import sys

PALETTES=[
    [47,29,5,95,69,113,7,0,35,21,110,92,50,86,27,2,37,60,26,4,100,24,36,112],
    [0,19,92,4,96,12,3,95,42,10,25,28,93,90,88,1,87,22,20,7,41,13,5,83],
]


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    case=int(sys.argv[1])
    assert case in (1,2)
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'frame-cliques'))
    import seven_more as f

    n=len(f.old)
    S=[set(f.support(p)) for p in f.old]
    E={q for q in combinations(range(n),2) if q[1] in S[q[0]]}
    bases=[tuple(f.old.index(x) for x in b) for b in f.frames]
    assert bases==[tuple(range(3*i,3*i+3)) for i in range(7)]
    valid=[set(t) for t in product(*bases) if not any(q in E for q in combinations(t,2))]
    assert n==21 and len(E)==41
    assert len(valid)==(124 if case==1 else 99)
    indices=PALETTES[case-1]
    assert len(indices)==len(set(indices))==24
    valid=[valid[i] for i in indices]
    print(case,n)
    for p in f.old:
        print(*f.approximate(p))
    poles={}
    for x,y in combinations(f.old,2):
        p=f.cross(x,y)
        poles[f.support(p)]=p

    def blockers(sig):
        h={f.own[s] for s in sig if s in f.own}
        return tuple(sum(1<<j for j,c in enumerate(valid)
                         if h.isdisjoint(c) and not c.isdisjoint(t))
                     for t in sig)

    def emit(b,m):
        print(*m,*(i for v in b for i in f.approximate(v)))

    for method in (f.normal_candidates(poles),f.single_candidates()):
        data=list(method)
        print(len(data))
        for b,touch,h in data:
            # On disjoint bases the contact table gives the entire support.
            if not h:
                sig=tuple(tuple(sorted(bases[i][k] for i,k,z in touch if z==j))
                          for j in range(3))
            else:
                sig=tuple(f.support(p) for p in b)
            emit(b,blockers(sig))
    print(len(poles))
    for sig,p in sorted(poles.items()):
        v=f.old[sig[0]]
        w=f.cross(p,v)
        emit((p,v,w),(blockers((sig,(),()))[0],0,0))
    targets=[sum(1<<j for j,c in enumerate(valid) if i in c) for i in range(n)]
    print(*targets)
    pairs=[q for q in combinations(range(n),2) if q not in E]
    print(len(pairs))
    for i,j in pairs:
        print(i,j)


if __name__=='__main__':
    main()
