"""Height-six catalogue and eight exact witnesses for 067n."""
from itertools import combinations, product
from math import gcd

from coloop import dot, line, orbit, pairing, seeds


# A through F are numbered 0 through 5. For a two-index key the
# second seed has its last two coordinates interchanged.
MASKS = {
    (1,): 0x17f80004804affff080867fe000080002fc99f3308001837ff8300000004394e598784,
    (2,): 0x17f000440446356d1af0296a290088000819931b2804c90d3b0e841800357178432600,
    (3, 3): 0xfe800888089affb080851cf12000c0424c98e3308021a14b2c5a180001d1d4708c500,
    (3, 4): 0xfe800888089af7b088c51cf12000c0420c9863308021a1cb2c5a180001d1d4708c500,
    (3, 5): 0xfe800888089af7b080c51cf12000c0420c98e3308021a1cb2c5a180001d1d4708c500,
    (4, 4): 0xfe800088089af7b088c55df1200040020c9863308021a1cb6c5a180001d1d4708c500,
    (4, 5): 0xfe800088089af7b080c55df1200040020c98e3308021a1cb6c5a180001d1d4708c500,
    (5, 5): 0xfe800088089af7b080c51df1200040420c98e3308021a1cb6c5a180001d1d4708c500,
}


def third(x,y):
    a,b,c = x
    d,e,f = y
    u = b*f-c*e, c*d-a*f, a*e-b*d
    h = gcd(*u)
    return line(tuple(t//h for t in u))


def bases(G):
    out = set()
    for x,y in combinations(G,2):
        if not dot(x,y):
            z = third(x,y)
            if z in G:
                out.add(tuple(sorted((x,y,z))))
    return out


def catalogue():
    R = {line(v) for v in product(range(-6,7),repeat=3) if gcd(*v)==1}
    A = tuple(sorted(seeds[0]))
    B = {b for b in bases(R) if not pairing(b)} | {A}
    G = sorted(set().union(*B))
    print('primitive rays',len(R),'allowed bases',len(B),'covered rays',len(G))
    assert len(B)==136 and len(G)==277
    return G,B


def image(b, k=0, a=1, c=1, swap=False):
    def act(v):
        x,y,z = v
        if swap:
            y,z = z,y
        t = x,a*y,c*z
        return line(t[k:]+t[:k])
    return tuple(sorted(map(act,b)))


def listed_example():
    out = set().union(*(orbit(b) for b in seeds[:3]))
    for k,a,c in product(range(3),(-1,1),(-1,1)):
        out.update(image(b,k,a,c,a<0) for b in seeds[3:])
    return out


def count_check():
    # An independent check of the short hand count.
    core = set().union(*(orbit(b) for b in seeds[:3]))
    options = [
        [{image(b,k,a,c,swap) for b in seeds[3:]} for swap in (False,True)]
        for k,a,c in product(range(3),(-1,1),(-1,1))
    ]
    n0,t0 = 1000,1000
    full = []
    for choices in product(*options):
        B = core.union(*choices)
        V = set().union(*B)
        n0 = min(n0,len(V))
        t0 = min(t0,len(B))
        rays = [v for v in V if sorted(map(abs,v))==[0,3,4]]
        if not any(dot(x,y)==0 for x,y in combinations(rays,2)):
            full.append((len(V),len(B)))
    assert (n0,t0)==(88,43)
    assert full==[(91,46),(91,46)]


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    G,B = catalogue()
    count_check()
    for key,mask in MASKS.items():
        assert mask>>len(G)==0
        S = {v for i,v in enumerate(G) if mask>>i & 1}
        assert all(dot(x,y) for x,y in combinations(S,2))
        omitted = {image(seeds[key[0]])}
        if len(key)==2:
            omitted.add(image(seeds[key[1]],swap=True))
        assert {b for b in B if not S.intersection(b)}==omitted
    assert set(MASKS)=={(1,), (2,)} | {(i,j) for i in range(3,6) for j in range(i,6)}
    print('witnesses',len(MASKS))

    L = listed_example()
    V = set().union(*L)
    C = bases(V)
    assert L<=B and len(L)==43 and len(V)==88
    assert len(C-L)==3 and all(pairing(t) for t in C-L)
    print('listed',len(L),'rays',len(V),'additional bases',len(C-L))


if __name__ == '__main__':
    main()
