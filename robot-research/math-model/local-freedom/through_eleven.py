"""105. Exhaustive small graph part, rational examples and counts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'projective-incidences'))
from dense import children, edges, signs
from check_six import canon


CASES = """
A ahi bfg cej aj bi cg de df dh
B aij bej cdi ah bg cg df ef fh gh
C bfj cei ah ai aj bg cg de df dh gh
P ah ai aj bf bg bj ce cg ci de df dh ej fi gh
D adk bck ehj fgi aj bi ch dg ef
E adk bck efj aj bi ch dg ei fh gh gi
F aij bgh cdk ak bk cf de eh ej fg fi
"""


def graph(words):
    n = ord(max(''.join(words)))-96
    g = [0]*n
    for word in words:
        for i,j in combinations((ord(c)-97 for c in word),2):
            assert not (g[i] >> j) & 1 and i < j
            g[i] |= 1 << j
            g[j] |= 1 << i
    return tuple(g)


TABLE = {k:graph(words) for k,*words in map(str.split,CASES.strip().splitlines())}
LABEL = {canon(g):k for k,g in TABLE.items()}
P_EDGES = next(s.split()[1:] for s in CASES.splitlines() if s.startswith('P '))
P_MINUS = canon(graph([w for w in P_EDGES if w != 'bf']))


def drop(g, v):
    low = (1 << v) - 1
    return tuple((a & low) | ((a >> 1) & ~low) for i,a in enumerate(g) if i != v)


def classify(g):
    if len(g) < 10:
        return 'ordinary'
    # Test all induced ten-sets, including the graph itself at order ten.
    for h in ([g] if len(g) == 10 else [drop(g,i) for i in range(11)]):
        if edges(h) == 14 and all(a.bit_count() >= 2 for a in h) and canon(h) == P_MINUS:
            return 'forced'
    while len(g) >= 10:
        i = min(range(len(g)), key=lambda j:g[j].bit_count())
        if g[i].bit_count() >= 3:
            label = LABEL.get(canon(g), 'A')
            return {'P':'Petersen', 'A':'impossible'}.get(label,'ordinary')
        g = drop(g,i)
    return 'ordinary'


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def placed():
    X,Y,Z = (1,0,0),(0,1,0),(0,0,1)
    # B
    a,i,j = X,Y,Z
    b,c = (1,2,0),(1,0,2)
    d,e = cross(c,i),cross(b,j)
    f,g = cross(d,e),cross(b,c)
    h = cross(a,f)
    yield 'B',(a,b,c,d,e,f,g,h,i,j)
    # C
    a,h = X,Y
    i,j,d = (0,1,2),(0,1,-2),(1,0,3)
    e,f = cross(i,d),cross(j,d)
    c,b = cross(i,e),cross(j,f)
    g = cross(b,c)
    yield 'C',(a,b,c,d,e,f,g,h,i,j)
    # Petersen
    i,j,d,g = (0,1,2),(0,1,3),(1,0,4),(4,0,-7)
    b,c,e,f = cross(g,j),cross(g,i),cross(j,d),cross(i,d)
    yield 'P',(a,b,c,d,e,f,g,h,i,j)
    # D
    a,d,k = X,Y,Z
    j,g = (0,1,2),(1,0,3)
    b = (5,6,0)
    c = cross(k,b)
    h,i = cross(c,j),cross(b,g)
    e,f = cross(j,h),cross(g,i)
    yield 'D',(a,b,c,d,e,f,g,h,i,j,k)
    # E
    b,c,j,g = (1,2,0),(-2,1,0),(0,9,-20),(1,0,3)
    h,i = cross(c,g),cross(b,g)
    e,f = cross(j,i),cross(j,h)
    yield 'E',(a,b,c,d,e,f,g,h,i,j,k)
    # F
    a,i,j = X,Y,Z
    k,f,e = (0,1,2),(1,0,3),(6,5,0)
    b = (15,-4,2)
    c,d = cross(k,f),cross(k,e)
    h,g = cross(b,e),cross(b,f)
    yield 'F',(a,b,c,d,e,f,g,h,i,j,k)
def verify():
    assert len(LABEL) == 7
    for label,v in placed():
        assert all(any(cross(a,b)) for a,b in combinations(v,2))
        g = tuple(sum(1 << j for j,b in enumerate(v) if not dot(a,b)) for a in v)
        assert g == TABLE[label]
    assert {canon(graph([w for w in P_EDGES if w != e])) for e in P_EDGES} == {P_MINUS}
    expected = {(10,16):(1,0,1,0), (10,15):(32,1,1,0),
                (11,18):(4,0,7,0), (11,17):(137,1,7,1)}
    groups = {()}
    found = set()
    for n in range(1,12):
        threshold = [0]*10+[13,15]
        if n >= 10:
            assert threshold[n] - (2*threshold[n])//n >= threshold[n-1]
        groups = {h for g in groups for h in children(g, threshold[n])}
        core = {g for g in groups if all(a.bit_count() >= 3 for a in g)}
        survivors = {canon(g) for g in core if signs(g)}
        assert survivors == {canon(g) for g in TABLE.values() if len(g) == n}
        print(n,len(groups),len(core),len(survivors))
        found.update(survivors)
        if n < 10:
            continue
        top = max(map(edges,groups))
        for m in (top,top-1):
            rows = Counter(classify(g) for g in groups if edges(g)==m)
            assert tuple(rows[k] for k in ("ordinary","Petersen","impossible","forced")) == expected[n,m]
            print(n,m,rows)
    assert found == set(LABEL)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
