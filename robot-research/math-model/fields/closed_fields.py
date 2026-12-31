"""Compute the missing-support exceptions for closed sets in 049zk."""
from itertools import combinations
from collections import Counter
from closed_pairs import graphs,roles,roots


def extends(H,T,M,R,status,removed):
    V=set(range(len(H)))-removed
    available=V-set().union(*(G for i,G in enumerate(R) if status>>i&1))
    required=[t for t in T if t<=V]
    required.extend(t for i,t in enumerate(M) if t<=V and not (status>>i&1))
    for k in range(len(available)+1):
        for selection in combinations(available,k):
            U=set(selection)
            if all(U.isdisjoint(H[i]) for i in U) and all(t&U for t in required):
                return True
    return False


def main():
    before=Counter()
    after=Counter()
    for H in graphs():
        h=len(H)
        if h>7:
            continue
        for T,M,R,bad,hits in roles(H):
            free=[i for i,G in enumerate(R)
                  if len(G)==1 and len(H[next(iter(G))])>=3]
            for t in range(1<<len(free)):
                absent=[free[i] for i in range(len(free)) if t>>i&1]
                W=set().union(*(R[i] for i in absent))
                mask=bad
                for i in absent:
                    mask&=~hits[i]
                if not mask:
                    continue
                d=roots(H,T,W,set())
                before[h,d]+=1
                choices=[s for s in range(1<<len(R)) if mask>>s&1]
                assert all(not extends(H,T,M,R,s,set()) for s in choices)
                if not all(any(extends(H,T,M,R,s,{v}) for s in choices)
                           for v in range(h)):
                    continue
                after[h,d]+=1
                if d>2:
                    E=sorted((i,j) for i in range(h) for j in H[i] if i<j)
                    print("H",E,"matched",M,"absent",W,"status",choices)
                    print("roles",R)
    print("Before deletions",sorted(before.items()))
    print("After deletions",sorted(after.items()))


if __name__=="__main__":
    main()
