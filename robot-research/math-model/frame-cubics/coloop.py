"""Direct integer checks of the six seed orbits and ten witnesses in 067l."""
from itertools import combinations, permutations, product
from math import gcd


def line(v):
    assert gcd(*v) == 1
    s = next(z for z in v if z)
    return tuple(-x for x in v) if s<0 else v


def orbit(b):
    def act(v, start, sign):
        return line(tuple(sign[i]*v[(start+i)%3] for i in range(3)))
    return {tuple(sorted(act(v, k, (1,a,c)) for v in b))
            for k,a,c in product(range(3),(-1,1),(-1,1))}


seeds = [
    ((1,0,0), (0,1,0), (0,0,1)),
    ((1,0,0), (0,1,1), (0,1,-1)),
    ((0,1,1), (1,1,-1), (2,-1,1)),
    ((1,1,1), (2,1,-3), (4,-5,1)),
    ((3,0,-4), (4,-5,3), (4,5,3)),
    ((0,1,1), (3,2,-2), (4,-3,3)),
]


def dot(x, y):
    return sum(a*b for a,b in zip(x, y))


def pairing(b):
    return sum(x[0]*y[1]*z[2] for x,y,z in permutations(b))


def construct():
    O = [orbit(b) for b in seeds]
    B = set().union(*O)
    G = set().union(*B)
    J = {x: {y for y in G if not dot(x,y)} for x in G}
    C = {tuple(sorted((x,y,z))) for x in G for y in J[x] for z in J[x]&J[y]}
    assert C == B
    assert {b for b in B if pairing(b)} == O[0]
    for i in [1,2,3,5]:
        assert all(any(sum(x in t for t in B) >= 3 for x in q) for q in O[i])
    return O,B,G,J


# Bit j means the ray at index j, starting at zero, in sorted(G).
# Each of the six selections misses just the corresponding seed basis.
basis_masks = [
    0x500d8005d284650809ca92,
    0x2a80002df68a99a80323001,
    0x22806600be9819a90067540,
    0x22806600be9813a90067540,
    0x2280ee001e9813a90067540,
    0x22806e003e9813a90067540,
]

# Each selection meets every basis and violates just one extra pair.
pair_masks = [
    (((0,4,-3), (3,-3,-4)), 0x2a11026ba0c298a2a331013),
    (((1,-4,-5), (2,3,-2)), 0x10ae11960007640d7c0056c),
    (((1,-3,-2), (1,-1,2)), 0x502410b7400d64655891129),
    (((1,-2,-1), (3,4,-5)), 0x5009a6019624652a01ce96),
]


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    O,B,G,J = construct()
    assert list(map(len,O)) == [1,3,12,12,6,12]
    assert len(B)==46 and len(G)==91
    E = {(x,y) for x in G for y in J[x] if x<y and not J[x]&J[y]}
    assert len(E)==54 and sum(map(len,J.values()))==384

    def decode(mask):
        assert mask>>len(G)==0
        return {x for i,x in enumerate(sorted(G)) if mask>>i & 1}

    for seed,mask in zip(seeds,basis_masks,strict=True):
        S = decode(mask)
        assert all(dot(x,y) for x,y in combinations(S,2))
        assert {b for b in B if not S.intersection(b)}=={tuple(sorted(seed))}
    necessary = set()
    for pair,mask in pair_masks:
        S = decode(mask)
        assert all(len(S.intersection(b))==1 for b in B)
        assert {e for e in E if S.issuperset(e)}=={pair}
        necessary.update(orbit(pair))
    assert len(necessary)==48
    assert E-necessary==orbit(((0,0,1),(4,-3,0)))
    print('rays',len(G),'bases',len(B),'extra pairs',len(E))
    print('basis deletions',len(B),'necessary extra pairs',len(necessary))


if __name__ == '__main__':
    main()
