"""057zzo. A loose cubic slot at a private mate on 25 real rays."""
from private_anchor import combinations, model, selections


def run(kind):
    V,w,edges,perp = model(kind)
    if kind == 'P':
        V = V[:20]

    def fresh(x,A):
        return all(any(any(c) for c in perp(x,y)) for y in A)

    def neighbour(x,y):
        return 1 in edges([x,y])[0]

    records = {}

    def check(W,u,case):
        old = edges(W)
        if u is None:
            y = None
            avoid = {w}
        else:
            y = perp(W[w],W[u])
            if not fresh(y,W):
                return
            avoid = edges(W+[y])[-1]
            assert {u,w} <= avoid
        rows = list(selections(old,avoid))
        assert rows
        fixed = set.intersection(*rows)
        assert len(fixed) <= 1

        def exceptional(x):
            H = {i for i,v in enumerate(W) if neighbour(x,v)}
            return all(r&H for r in rows)

        seen = []
        exceptions = []
        for i,j in combinations(range(len(W)),2):
            t = perp(W[i],W[j])
            if not fresh(t,W+seen):
                continue
            seen.append(t)
            if any(neighbour(t,W[b]) for b in fixed):
                continue
            if exceptional(t):
                exceptions.append(t)
        if y is None:
            assert not fixed and not exceptions
        else:
            for t in exceptions:
                if not fresh(t,[y]) or neighbour(t,y):
                    continue
                x = perp(y,t)
                z = perp(x,t)
                if fresh(x,W+[y,t]) and fresh(z,W+[y,x,t]):
                    assert not exceptional(z)

        records.setdefault(case,[]).append((len(rows),len(fixed),len(exceptions)))

    g = edges(V)
    for u in sorted(g[w]):
        check(V,u,kind)
        if kind != 'P':
            continue
        for i,j in combinations(range(len(V)),2):
            if j in g[i] and not g[i]&g[j]:
                check(V+[perp(V[i],V[j])],u,'P plus completion')

    if kind == 'P':
        for i in range(len(V)):
            if i == w:
                continue
            z = perp(V[w],V[i])
            for q in (z,perp(V[w],z)):
                if fresh(q,V):
                    check(V+[q],len(V),'P plus u')
        check(V,None,'P generic')
    for case,data in records.items():
        a,b,c = zip(*data)
        print(case,len(data),min(a),max(a),sum(b),sum(c))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for label in 'ABP':
        run(label)
