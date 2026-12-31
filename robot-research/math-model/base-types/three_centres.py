"""056bs. Exact checks for six bases at three pairwise nonorthogonal centres."""
from fractions import Fraction
from itertools import combinations, product


# Rational closed intervals. Only addition, negation and multiplication are used.
def interval(a):
    return a if isinstance(a, tuple) else (a, a)


def add(*args):
    return tuple(map(sum, zip(*(interval(a) for a in args))))


def mul(a,b):
    v=[s*t for s,t in product(interval(a), interval(b))]
    return min(v),max(v)


def neg(a):
    x,y=interval(a)
    return -y,-x


def dot(a,b):
    return add(*(mul(s,t) for s,t in zip(a,b)))


def excludes_zero(a):
    x,y=interval(a)
    return y<0 or x>0


def distinct(a,b):
    return any(excludes_zero(add(mul(a[i],b[j]),neg(mul(a[j],b[i]))))
               for i,j in combinations(range(3),2))


def poly(t):
    return 3*t**4-37*t**3+102*t**2-180*t+450


def example():
    d=(Fraction(32748,10000), Fraction(32749,10000))
    assert poly(d[0])>0>poly(d[1])
    x=add(10,mul(2,mul(d,d)),d)
    y=add(5,mul(d,d),mul(-2,d))
    return [
        (add(mul(y,y),25),neg(mul(x,y)),mul(-5,x)), (0,5,neg(y)),
        (add(2,neg(d)),add(mul(2,d),1),-5), (-1,2,d),
        (13,5,-1), (0,1,5), (2,1,1), (1,0,-2),
        (1,0,0), (0,1,0), (2,1,0), (-1,2,0),
        (x,y,5), (-2,5,-1), (0,0,1)
    ]


def main():
    rays=example()
    bases=[(i,i+1,12+i//4) for i in range(0,12,2)]
    extras=[(0,4),(2,6),(1,8),(3,10),(5,8),(6,11),(7,9)]
    pairs={e for b in bases for e in combinations(b,2)}
    pairs.update(extras)
    # The zero products are identities proved in the note. Rule out
    # every other perpendicularity and every accidental coincidence.
    for i,j in combinations(range(15),2):
        assert distinct(rays[i],rays[j])
        assert excludes_zero(dot(rays[i],rays[j]))==((i,j) not in pairs)
    triangles=[b for b in combinations(range(15),3)
               if all(e in pairs for e in combinations(b,2))]
    assert triangles==bases
    types=set()
    essential=set()
    for vals in product((0,1),repeat=15):
        sums=[sum(vals[i] for i in b) for b in bases]
        if max(sums)>1:
            continue
        failures=[i for i,t in enumerate(sums) if not t]
        failures.extend(6+i for i,(a,b) in enumerate(extras) if vals[a]+vals[b]>1)
        if not failures:
            types.add(''.join(map(str,vals[12:])))
        elif not any(vals[12:]) and len(failures)==1:
            essential.add(failures[0])
    assert essential==set(range(13))
    assert types=={f'{i:03b}' for i in range(1,8)}
    print('rays',len(rays),'bases',len(bases),'extras',len(extras))
    print('type',*sorted(types))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
