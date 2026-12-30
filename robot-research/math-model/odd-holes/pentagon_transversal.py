"""Directional inequalities for a pentagon transversal in 052d."""
from collections import Counter
from itertools import product

I = range(5)
S = 100000


def possible(r, edges, shared, outside):
    # L,H bound S times the five squared diagonal inner products.
    L,H = [0]*5,[S]*5
    for _ in range(8):
        def cap(i, step):
            # At x_i the neighbor in direction step is the other neighbor,
            # away from the middle of the length-two path.
            i %= 5
            edge = i if step == 1 else i-1
            near = i-1 if step == 1 else i
            m = r[(i+step)%5]-edges[edge]
            t = L[i] if m>=shared[edge] else H[i]
            return S*(outside[i]+shared[near]+m)+(shared[edge]-m)*t

        for i in I:
            a = cap(i-1,-1)
            b = cap(i+1,1)
            if min(a,b)<=S:
                return False
            H[i] = min(H[i], S - S*(S*a+S*b-S*S)//(a*b))
        for i in I:
            j,k = i-2,(i+2)%5
            L[i] = max(L[i], (S-H[j])*(S-H[k])//S)
            H[i] = min(H[i], S - (S*S-(S-L[j])*(S-L[k]))//S)
            if L[i]>H[i]:
                return False
    return True


def check():
    T,n = 12,29
    counts = Counter()
    for r in product(range(1,T-8),repeat=5):
        if any(r[i]+r[i-1]==2 for i in I):
            continue
        available = 3*T-n-(sum(r)-5)
        if available<0:
            continue
        caps = tuple(T-x-(5 if x<=2 else 4) for x in r)
        for edges in product(range(2),repeat=5):
            single = tuple(r[i]-edges[i-1]-edges[i] for i in I)
            disjoint = T-sum(r)+sum(edges)
            if min(single)<0 or disjoint<0:
                continue
            b = tuple(r[i-1]+r[(i+1)%5]-edges[i-1]-edges[i] for i in I)
            for shared in product(*(range(v+1) for v in edges)):
                if sum(shared)>available:
                    continue
                floor = tuple(b[i]+shared[i-1]+shared[i] for i in I)
                # The cap in either direction must be strictly above one.
                low = tuple(max(floor[i], 2+r[i-1]-edges[i-1],
                                2+r[(i+1)%5]-edges[i]) for i in I)
                for k in product(*(range(a,c+1) for a,c in zip(low,caps))):
                    if any(not edges[i-1] and k[i]+k[i-1]>T-4 for i in I):
                        continue
                    outside = tuple(x-y for x,y in zip(k,floor))
                    if sum(outside)+sum(shared)>disjoint+available:
                        continue
                    demand = 0
                    for i in I:
                        limit = caps[i]
                        if not edges[i-1]:
                            limit = min(limit,T-4-k[i-1])
                        if not edges[i]:
                            limit = min(limit,T-4-k[(i+1)%5])
                        demand += max(0,outside[i]-2*single[i]-(limit-k[i]))
                    if demand>disjoint:
                        continue
                    counts[sum(edges)] += 1
                    assert not possible(r,edges,shared,outside), (r,edges,shared,k)
    print(T,n,sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
