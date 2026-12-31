"""Small direct checks for 056bl, using the exact graphs of 028b and 053."""
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'plane-types'))
import coplanar as co


def verify(name, adj, v):
    bases = [b for b in co.sc.triangles(adj) if v not in b]

    def extends(bases, chosen):
        for t in bases:
            if chosen.isdisjoint(t):
                return any(extends(bases, chosen | {i})
                           for i in t if adj[i].isdisjoint(chosen))
        return True

    assert not extends(bases,{v})
    optional = [i for i in range(len(bases))
                if not extends(bases[:i]+bases[i+1:],{v})]
    assert len(bases) - len(optional) == 11
    if name == 'O15+1':
        assert optional and bases[optional[0]] == {3,17,20}
    else:
        assert not optional
    print(name, len(bases), 'bases, eleven essential')
    active=set(range(len(adj)))-{v}-adj[v]
    extras=[(i,j) for i,j in combinations(sorted(active),2) if j in adj[i]
            and not any(i in b and j in b for b in bases)]
    for i,j in extras:
        adj[i].remove(j)
        adj[j].remove(i)
        redundant={('O15+1',6,20), ('B',2,14)}
        assert extends(bases,{v}) == ((name,i,j) not in redundant)
        adj[i].add(j)
        adj[j].add(i)


def main():
    old = co.sc.ex
    rays = json.loads(old.SOURCE.read_text())['rays']
    extended = rays + [old.normal(rays[3],rays[17])]
    verify('O15', old.edges(rays), 19)
    verify('O15+1', old.edges(extended), 19)
    for name,p in [('A',(14,19)),('B',(2,14))]:
        a = co.labelled(name)
        co.sixteen.join(a,*p)
        adj = [{j for j in range(len(a)) if x>>j & 1} for x in a]
        verify(name,adj,20)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
