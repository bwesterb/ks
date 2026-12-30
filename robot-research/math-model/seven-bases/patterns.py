"""Generate up to seven active contexts for 027. No input data."""
from itertools import combinations, permutations
from collections import Counter


def edges(contexts):
    return {tuple(sorted(e)) for c in contexts for e in combinations(c,2)}


def valid(contexts):
    n = len(set().union(*contexts))
    adj = [set() for _ in range(n)]
    for x,y in edges(contexts):
        adj[x].add(y)
        adj[y].add(x)
    for x,y in combinations(range(n),2):
        if len(adj[x]&adj[y])>1:
            return False
    # No active ray is perpendicular to both endpoints of a pair.
    return all(not adj[c[0]]&adj[c[1]] for c in contexts if len(c)==2)


def shapes(m,t,minimum=16):
    # The first t contexts are pairs. A shared ray is its list of
    # incident contexts. There can be at most one pair on this list.
    sizes = [2]*t + [3]*(m-t)
    slack = sum(sizes)-minimum
    masks = [indices for d in range(2,slack+2)
             for indices in combinations(range(m),d) if indices[1]>=t]
    reorder = [p+q for p in permutations(range(t)) for q in permutations(range(t,m))]
    seen = set()

    def visit(shared,budget,start):
        counts = Counter(i for s in shared for i in s)
        if any(counts[i]>sizes[i] for i in range(m)):
            return
        # The private positions can be numbered in any order.
        rays = shared + tuple((i,) for i in range(m) for _ in range(sizes[i]-counts[i]))
        cc = [tuple(x for x,s in enumerate(rays) if i in s) for i in range(m)]
        if valid(cc) and tuple(sorted(shared)) not in seen:
            seen.update(tuple(sorted(tuple(sorted(p[i] for i in s)) for s in shared))
                        for p in reorder)
            yield cc
        for j in range(start,len(masks)):
            s = masks[j]
            if len(s)-1>budget or any(len(set(s)&set(a))>=2 for a in shared):
                continue
            yield from visit(shared+(s,),budget-len(s)+1,j+1)

    if slack>=0:
        yield from visit((),slack,0)


def all_shapes():
    for m in (6,7):
        for t in range(2,3*m-16+1):
            yield from shapes(m,t)


def render(contexts):
    # Pack each context as a bit mask.
    return ' '.join(map(str,[len(contexts)]+[sum(1<<x for x in c) for c in contexts]))


if __name__ == '__main__':
    data = list(all_shapes())
    for cc in data:
        print(render(cc))
