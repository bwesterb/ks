"""105b. Realizability, short integer examples, and the golden-ratio obstruction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from sympy import ZZ
from sympy.polys.rings import ring

import through_eleven as small

HERE = Path(__file__).resolve().parent
R, A, B, T = ring('A,B,T',ZZ)
I, O = R.one, R.zero

# Each line gives a graph, then the start and reconstruction instructions.
# A three-letter instruction xyz places x perpendicular to y and z.
CASES = """
3  ahl bek cfl dgk aj bj ci di eh fg ij    | ahlie cil flc jai bej keb dik gfk
6  ahl bgk cfl dek aj bj ci di eh fg ij    | ahlkj bjk ehk dke gkb flg clf ijc
17 agk bhj cel dfk al bl ci di ef gj hi    | agkej fek dkf lae bjl cel hjb idc
28 ajk bel cdl al bi ch dg ef fh fk gi gj hi | beljd ajl cdl gdj ibg hci feh kja
32 bgl cfk aj ak al bi ch de di dk eh el fg hj ij | bglje ajl hej ibj dei kad ckh fgc
34 akl aj bg bi bl cg ch ck df di dk ef eh el fj gj hi | aklfc dfk efl hce idh bli gcb jaf
36 bgl cfk dej aj ak al bi ci di eh fh gh   | -
"""
GOLD = "chl dim ghk gij af ak am be bj bl cf de ek fj lm"
GOLD_STEPS = "chla fac kah ghk jgf blj ekb igj dei mal"

# These are the unused edges and the equations they impose, up to sign.
FINAL = {
    3: {'dg': A*(A*A*B+A*A+A*B*B-A*B*T+A*B+2*A*T*T+B*B*T*T-2*B*T**3+B*T*T+T**4)},
    6: {'di': A*B*(A*T*T+B*B+B*T*T+B*T+T*T)},
    17: {'hi': A*B*(A*B+A+B*B-B*T+B+T*T)},
    28: {'fk': A*(A+B*T*T-B*T+B)},
    32: {'fk': A},
    34: {'gj': A*B*(B-T+1)},
    13: {'dm': A*B*(A*A*B-(A+1)**2), 'im': A*B*(A-B+1)}
}


def scaled(v):
    x,y,z = v
    return (A*x,B*y,z)


def inner(v,w):
    return sum(a*b for a,b in zip(scaled(v),w))


def primitive(v):
    x,y,z = v
    d = x.gcd(y).gcd(z)
    assert d
    u = tuple(e//d for e in v)
    assert tuple(d*w for w in u) == v
    return u


def edge(x,y):
    return ''.join(sorted((x,y)))


def constraints(words):
    return {edge(x,y) for word in words for x,y in combinations(word,2)}


def reconstruct(idx,words,steps):
    edges = constraints(words)
    start,*rules = steps.split()
    basis = start[:3]
    coords = dict(zip(basis,[(I,O,O),(O,I,O),(O,O,I)]))
    u = start[3]
    assert all(edge(u,v) not in edges for v in basis)
    coords[u] = (I,I,I)
    covered = constraints([basis])
    if len(start)==5:
        w = start[4]
        j, = [j for j in range(3) if edge(w,basis[j]) in edges]
        point = [I,T]
        point.insert(j,O)
        coords[w] = tuple(point)
        covered.add(edge(w,basis[j]))
    for x,y,z in rules:
        assert x not in coords and y != z
        coords[x] = primitive(small.cross(scaled(coords[y]),scaled(coords[z])))
        covered.update([edge(x,y),edge(x,z)])
    assert set(coords)==set(''.join(words))
    assert covered <= edges and edges-covered==set(FINAL[idx])
    for x,y in covered:
        assert not inner(coords[x],coords[y])
    for (x,y),p in FINAL[idx].items():
        assert inner(coords[x],coords[y]) in (p,-p)
    if idx==34:
        assert 'fg' not in edges and not inner(coords['f'],coords['g'])
    return coords


def golden():
    coords = reconstruct(13,GOLD.split(),GOLD_STEPS)
    def zero(p):
        # Substitute B=A+1 and reduce modulo the minimal polynomial of A.
        assert not p.degree(T) > 0
        q = sum(c*A**i*(A+1)**j for (i,j,k),c in p.items()) if p else O
        return not q.rem(A*A-A-1)
    actual = set()
    for x,y in combinations(sorted(coords),2):
        a,b = coords[x],coords[y]
        assert not all(map(zero,small.cross(a,b)))
        if zero(inner(a,b)):
            actual.add(x+y)
    assert actual==constraints(GOLD.split()) and len(actual)==23
    print('Golden ratio',len(coords),'rays',len(actual),'pairs')


def core_list():
    groups = {()}
    for n in range(1,13):
        threshold = [0]*10+[13,15,18]
        if n>=10:
            assert threshold[n] - (2*threshold[n])//n >= threshold[n-1]
        groups = {h for g in groups for h in small.children(g,threshold[n])}
    core = [g for g in groups if all(a.bit_count() >= 3 for a in g)]
    survivors = sorted(g for g in core if small.signs(g))
    print('Order 12',len(groups),'graphs',len(core),'cores',len(survivors),'pass signs')
    assert len(survivors)==42
    return survivors


def verify():
    cases = core_list()
    rejected = set()
    for row in CASES.strip().splitlines():
        left,steps = row.split('|')
        tag,*words = left.split()
        i = int(tag)
        assert small.graph(words)==cases[i]
        if i==36:
            assert constraints(words)==constraints(
                'aj ak al bi ci di eh fh gh blg ckf dje'.split())
        else:
            reconstruct(i,words,steps)
        rejected.add(i)

    examples = set()
    for row in (HERE/'twelve.txt').read_text().splitlines():
        j,*points = row.split()
        i = int(j)
        v = [tuple(map(int,t.split(','))) for t in points]
        assert len(v)==12 and all(len(a)==3 for a in v)
        assert all(any(small.cross(a,b)) for a,b in combinations(v,2))
        assert max(abs(x) for a in v for x in a) <= 5
        g = tuple(sum(1 << k for k,b in enumerate(v) if not small.dot(a,b)) for a in v)
        assert g == cases[i]
        examples.add(i)
    assert len(rejected) == 7 and len(examples) == 35
    assert examples == set(range(42))-rejected
    print('Integer examples',Counter(small.edges(cases[i]) for i in examples))
    golden()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
