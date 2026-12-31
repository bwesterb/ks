"""057zzj. Two private slots facing a private mate."""
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'plane-types'))
import coplanar as co
import example as ex


def model(kind):
    if kind == 'P':
        V = json.loads(ex.SOURCE.read_text())['rays']
        V.append(ex.normal(V[3],V[17]))
        return V, 19, ex.edges, ex.normal
    if kind == 'A':
        D = ((1,0),)*3
    else:
        D = ((0,1),(-1,1),(1,0))

    def perp(x,y):
        a,b = [[co.mul(c,d) for c,d in zip(v,D)] for v in (x,y)]
        return [co.add(co.mul(a[i-2],b[i-1]),co.neg(co.mul(a[i-1],b[i-2])))
                for i in range(3)]

    def dot(u,v):
        a,b,c = [co.mul(co.mul(x,y),d) for x,y,d in zip(u,v,D)]
        return co.add(co.add(a,b),c)

    def edges(rays):
        return [{j for j,y in enumerate(rays) if dot(x,y) == (0,0)} for x in rays]

    if kind == 'A':
        V = [[(i,0) for i in p] for p in co.INTEGER]
    else:
        # The construction in coplanar.golden, retaining the coordinates.
        assert kind == 'B'
        V = [None]*21
        for j,v in [(0,(1,0,0)),(1,(0,1,0)),(17,(0,0,1)),(2,(0,1,1)),(4,(1,0,1))]:
            V[j] = [(q,0) for q in v]
        for i,j,k in [(6,0,2),(7,1,4),(11,6,7),(9,7,11),(12,6,11),(3,2,9),(5,4,12),
                      (18,2,3),(19,4,5),(20,17,18),(8,3,9),(10,5,8),(13,7,10),
                      (14,7,13),(15,3,12),(16,12,15)]:
            V[i] = co.normal(perp(V[j],V[k]))
    G = co.labelled(kind)
    co.sixteen.join(G,*((14,19) if kind == 'A' else (2,14)))
    assert [sum(1<<j for j in w) for w in edges(V)] == G
    return V,20,edges,perp


def selections(g,zeros):
    tris = co.sc.triangles(g)

    def visit(p,b):
        q = [t-b for t in tris if not t&p]
        if not q:
            yield p
            return
        for i in min(q,key=len):
            yield from visit(p|{i},b|g[i])

    return visit(set(),zeros)


def fixed(kind):
    V,w,edges,perp = model(kind)
    g = edges(V)

    def fresh(p,A):
        return all(any(any(c) for c in perp(p,q)) for q in A)

    for u in sorted(g[w]):
        y = perp(V[u],V[w])
        assert fresh(y,V)
        assert edges(V+[y])[-1] == {u,w}
        count = 0
        for z in range(len(V)):
            if z in (u,w):
                continue
            x = perp(y,V[z])
            if not fresh(x,V+[y]):
                continue
            t = perp(x,V[z])
            if not fresh(t,V+[y,x]):
                continue
            a = edges(V+[y,x,t])
            assert next(selections(a,{u}),None) is not None
            count += 1
        print(kind,'u',u,'distinct',count)


def free():
    V = json.loads(ex.SOURCE.read_text())['rays']
    g = ex.edges(V)
    w = 19
    for u in sorted(g[w]):
        y = ex.normal(V[u],V[w])
        assert ex.edges(V+[y])[-1] == {u,w}
        choices = list(selections(g,{u,w}))
        assert choices and not set.intersection(*choices)
        bad = []
        for i,j in combinations(range(20),2):
            x = ex.normal(V[i],V[j])
            if any(not ex.nonzero(ex.normal(v,x)) for v in V+bad):
                continue
            N = {i for i,v in enumerate(V) if ex.dot(v,x) == ex.ZERO}
            if all(N&p for p in choices):
                bad.append(x)
        assert len(bad) <= 1
        print('free u',u,'choices',len(choices),'exceptions',len(bad))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for kind in 'ABP':
        fixed(kind)
    free()
