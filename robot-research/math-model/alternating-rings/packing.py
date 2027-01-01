"""102c. Integral ring packing, including a small exhaustive cross-check."""
from itertools import combinations, permutations, product
from random import Random


def circulation(n, arcs):
    """Minimize integral total length by cancelling negative residual cycles."""
    flow = [0]*len(arcs)
    while True:
        moves = []
        for i, (x, y, length, cap) in enumerate(arcs):
            if flow[i] < cap:
                moves.append((x, y, length, i, 1))
            if flow[i]:
                moves.append((y, x, -length, i, -1))
        d = [0]*n
        prev = [None]*n
        for _ in range(n):
            end = None
            for x, y, length, i, sign in moves:
                if d[y] > d[x]+length:
                    d[y] = d[x]+length
                    prev[y] = x, i, sign
                    end = y
            if end is None:
                break
        if end is None:
            break
        v = end
        for _ in range(n):
            v = prev[v][0]
        u = v
        cycle = []
        while True:
            u, i, sign = prev[u]
            cycle.append((i,sign))
            if u == v:
                break
        assert sum(arcs[i][2]*sign for i,sign in cycle) < 0
        units = min(arcs[i][3]-flow[i] if sign == 1 else flow[i] for i,sign in cycle)
        for i,sign in cycle:
            flow[i] += units*sign

    balance = [0]*n
    value = dual = 0
    for (x,y,length,cap),f in zip(arcs,flow):
        assert 0 <= f <= cap
        balance[x] -= f
        balance[y] += f
        value -= f*length
        dual += cap*max(0,d[y]-d[x]-length)
    assert not any(balance) and dual == value
    return value,flow,d


def packing(rank, cliques, extras, costs):
    """Vertex i is at rank[i]. Costs are finite, with H denoting infinity."""
    w, m, e = costs
    n = len(rank)
    H = 1+sum(w)+sum(m)+sum(e)
    # 4v,4v+1 are inlet and outlet of L(v). 4v+2,4v+3 are those of R(v).
    arcs = []
    for v in range(n):
        arcs.append((4*v,4*v+1,0,w[v]))
        arcs.append((4*v+2,4*v+3,0,w[v]))
    pairs = dict(zip(extras,e))
    for f,price in zip(cliques,m):
        a = sorted(f,key=rank.__getitem__)
        for x,v in zip(a,a[1:]+a[:1]):
            arcs.append((4*x+1,4*v+2,-int(rank[x]>rank[v]),price))
        for edge in combinations(sorted(f),2):
            assert edge not in extras
            pairs[edge] = H
    for (x,v),price in pairs.items():
        assert rank[x] != rank[v]
        arcs.append((4*v+3,4*x,int(rank[x]>rank[v]),price))
        arcs.append((4*x+3,4*v,int(rank[v]>rank[x]),price))
    value,flow,d = circulation(4*n,arcs)
    deleted = {v for v in range(n) if d[4*v+1]>d[4*v] or d[4*v+3]>d[4*v+2]}
    selected = {v for v in range(n) if v not in deleted and d[4*v+1]>d[4*v+3]}
    assert cost(deleted,selected,cliques,extras,costs) <= value
    return value,deleted,selected


def cost(deleted, selected, cliques, extras, costs):
    w, m, e = costs
    if any(len(selected.intersection(f))>1 for f in cliques):
        return float('inf')
    return (sum(w[v] for v in deleted)
            +sum(price for f,price in zip(cliques,m) if not (deleted|selected).intersection(f))
            +sum(price for (u,v),price in zip(extras,e) if u in selected and v in selected))


def check():
    rng = Random(102)
    positive = 0
    for n in (4,5,6):
        for trial in range(12):
            cliques = [f for k in (2,3,4) for f in combinations(range(n),k)
                       if rng.randrange(k+2)==0]
            other = [p for p in combinations(range(n),2)
                     if not any(set(p)<=set(f) for f in cliques)]
            extras = [p for p in other if rng.randrange(2)]
            costs = [[rng.randrange(1,8) for _ in a] for a in (range(n),cliques,extras)]
            best = min(cost({i for i,a in enumerate(s) if a==2},
                            {i for i,a in enumerate(s) if a==1},cliques,extras,costs)
                       for s in product(range(3),repeat=n))
            # Circular rotation does not change savings.
            bound = min(packing((0,)+tail,cliques,extras,costs)[0]
                        for tail in permutations(range(1,n)))
            assert bound == best
            positive += best>0
    print('36 exact comparisons, positive optimum in',positive)


if __name__ == '__main__':
    check()
