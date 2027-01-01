"""095d. Check the surviving records at fifteen interiors and ten sides."""
from collections import Counter
import lzma
from pathlib import Path

from eleven_sides import read_graph
from recover14 import fixed_by_index, TYPES

DATA = Path(__file__).with_name('ten_sides.xz')


def edge(bits,a,b):
    assert a < b
    return (int(bits) >> (b*(b-1)//2+a)) & 1


def identify(line):
    graph,octants,pairs,*labels = line.split()
    assert len(labels)==3 and len(octants)==15
    adj = read_graph(graph)
    sides = {(i,j) for i in range(15) for j in adj[i] if i<j and not adj[i]&adj[j]}
    assert len(sides)==10 and sum(map(len,adj))==20 and all(adj)
    fixed = fixed_by_index(line,distinct=False)
    assert all(abs(c)%2 for v in fixed.values() for c in v)
    rays = set(fixed.values())
    if len(rays)<len(fixed):
        return len(fixed),'duplicate'
    for name,copies in TYPES[:3]:
        assert name in ('ck31','peres33','I34')
        if any(c <= rays for c in copies):
            return len(fixed),name

    # These are precisely the inputs used in the hand argument of 095d.
    # In the completion.py encoding 3 means the ordinary coordinate 2.
    assert fixed[0]==(1,1,1)
    assert fixed[1]==(3,-1,-1)
    assert fixed[13]==(1,-1,1)
    assert octants[0]=='0' and octants[1]=='1' and octants[7:9]=='20'
    assert edge(labels[0],0,7) and edge(labels[2],1,8)
    assert (7,8) in sides and edge(pairs,7,8)
    return len(fixed),'last two'


def verify(rows=None):
    with lzma.open(DATA,'rt',encoding='ascii') as f:
        saved = f.read().splitlines()
    if rows is not None:
        assert Counter(rows)==Counter(saved)
    counts = Counter(map(identify,saved))
    print('Ten sides',len(saved),counts)
    assert len(saved)==2363
    assert counts=={(12,'ck31'):1265,(13,'ck31'):714,(14,'ck31'):102,
                    (13,'I34'):254,(14,'I34'):14,(14,'duplicate'):5,
                    (15,'duplicate'):7,(12,'last two'):2}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions')
    verify()
