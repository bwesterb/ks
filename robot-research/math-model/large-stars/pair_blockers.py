"""057zzl. A private mate with two incoming cubic slots."""
from private_anchor import model, combinations


def check(kind):
    V,w,edges,perp = model(kind)
    if kind == 'P':
        V = V[:20]
    g = edges(V)
    for u in sorted(g[w]):
        y = perp(V[u],V[w])
        pairs = [(i,j) for i,j in combinations(range(len(V)),2)
                 if j in g[i] and not g[i]&g[j] and {i,j}.isdisjoint((u,w))]
        for i,j in pairs:
            x = perp(V[i],V[j])
            assert 1 not in edges([y,x])[0]
        print(kind,'u',u,'pairs',len(pairs))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for kind in 'ABP':
        check(kind)
