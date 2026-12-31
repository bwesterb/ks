"""Verify the distributions and the five-mark exception in 073b."""
from itertools import combinations, combinations_with_replacement
from seventeen import Y, extra, graph

# Each entry is a colouring, written as the set of its ones in binary.
witnesses = {
    '0000': [17539, 17539, 33347, 65596, 65596, 14348, 107360, 64256],
    '0001': [17539, 17539, 98883, 65596, 14348, 14348, 49584, 107360],
    '0011': [17539, 17539, 98364, 47116, 74592],
    '0012': [83075, 83075, 66115, 32828, 32828, 47116, 9056, 31488],
    '0022': [83075, 83075, 98883, 60, 60, 47116, 9056, 64256],
    '0120': [1155, 1155, 33347, 81980, 63500, 63500, 65968, 74592],
}


def colourings(rays):
    g=graph(rays)
    triples=[sum(1<<j for j in c) for c in combinations(range(len(g)),3)
             if all(g[i]>>j&1 for i,j in combinations(c,2))]
    assert all(any(z>>i&1 for z in triples) for i in range(len(g)))
    def visit(yes,no):
        b=next((x for x in triples if not x&yes),0)
        if not b:
            yield yes
            return
        for i in range(len(g)):
            if (b>>i&1) and not (no>>i&1):
                yield from visit(yes | 1<<i, no|g[i])
    return set(visit(0,0))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for s,distribution in witnesses.items():
        rays=Y+extra(tuple(map(int,s)))
        rows=colourings(rays)
        assert len(rows)==24
        assert set(distribution)<=rows
        maximum=max(sum(z>>i&1 for z in distribution) for i in range(17))
        assert (maximum,len(distribution))==((2,5) if s=='0011' else (3,8))
        if s=='0011':
            bad=[a for a in combinations_with_replacement(range(17),5)
                 if all(sum(z>>i&1 for i in a)>=2 for z in rows)]
            assert bad==[(0,13,14,15,16)] and rays[0]==(0,0,1)
        print(s,len(rows),maximum,len(distribution))
