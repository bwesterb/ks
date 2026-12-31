"""Verify invariant quadrants for the Yu-Oh planes, see 049t.

No options prints the table. Option --masks emits the mask input used in
the finite search. Each output row consists of a pole mask, the number
of maximal safe frame masks and those masks.
"""
import contextlib
import io
import sys
from functools import lru_cache
from itertools import combinations, permutations, product

# Keep the frame generator's printed stream available as input elsewhere.
with contextlib.redirect_stdout(io.StringIO()):
    import yu_completion as y

dot, perp, rational = y.dot, y.perp, y.rational
Y=tuple(sorted(y.P))
index={x:i for i,x in enumerate(Y)}
bodies={p for p in Y if dot(p,p)==3}
old_bases=[set(t) for t in combinations(Y,3)
           if all(not dot(p,q) for p,q in combinations(t,2))]


def images():
    for order in permutations(range(3)):
        for signs in product([-1,1],repeat=2):
            def image(x):
                return y.norm(tuple(s*x[i] for s,i in zip((*signs,1),order)))
            yield {x:image(x) for x in Y}


actions=list(images())


def least(P):
    return min(tuple(sorted(f[x] for x in P)) for f in actions)


def mask(P):
    return sum(1<<index[x] for x in P)


def right(x,z):
    a,b=x
    c,d=z
    return dot(a,c)+5*dot(b,d)==0 and dot(a,d)+dot(b,c)==0


def supports(x):
    return {p for p in Y if not dot(x[0],p) and not dot(x[1],p)}


def frame_slots(t):
    for x in t:
        p,=supports(x)
        w=y.field_cross(5,x,rational(p))
        assert supports(w)=={p}
        yield x,w,p


# Order as in yu_completion.py. Each slot is paired with its potential
# mate at the supporting pole.
F=[list(frame_slots(t)) for d in (1,5) for t in sorted(y.frames[d])]
C=[(rational(x),supports(rational(x))) for x in sorted(y.C)]
positions=[v for t in F for slot in t for v in slot[:2]]
assert len(set(positions))==len(positions)==72
assert not any(right(x,z) for x in positions for z,_ in C)
assert all(right(x,w) for t in F for x,w,_ in t)
assert all(right(t[i][0],t[j][0]) for t in F for i,j in combinations(range(3),2))
assert sum(right(x,z) for x,z in combinations(positions,2))==72


def seeds(P):
    """Old independent sets meeting every present pole basis."""
    triples=[t for t in old_bases if t<=set(P)]
    for k in range(len(P)+1):
        for s in combinations(P,k):
            S=set(s)
            if bodies<=set(P) and not S&bodies:
                continue
            if all(S&t for t in triples) and all(dot(p,q) for p,q in combinations(s,2)):
                yield S


def quadrants(p):
    choices=set()
    for u in Y:
        if dot(u,p):
            continue
        a,b=sorted((u,perp(u,p)))
        for sign in (-1,1):
            choices.add((a,tuple(sign*x for x in b)))
    return sorted(choices)


possible={p:quadrants(p) for p in Y}


def compatible(I,J):
    h=[dot(u,v) for u in I for v in J]
    return min(h)>=0 or max(h)<=0


def sign(x,y):
    # Sign of a + sqrt(5)*b. Equality of squares requires a=b=0.
    a=dot(x[0],y)
    b=dot(x[1],y)
    z=a if a*a>5*b*b else b
    return (z>0)-(z<0)


@lru_cache(maxsize=None)
def place(x,p,I):
    # A finite selection already perpendicular to p can hit only its
    # own mate there. Otherwise its projection must avoid the opposite
    # signs of the two boundary coordinates.
    return (not any(dot(v,p) for v in x)
            or sign(x,I[0])*sign(x,I[1])>=0)


def good(x,assignment):
    return all(place(x,p,I) for p,I in assignment)


def systems(A):
    forced=[x for x,U in C if U<=set(A)]

    def choices(p,done):
        return [I for I in possible[p]
                if all(not dot(p,q) or compatible(I,J) for q,J in done)
                and all(place(x,p,I) for x in forced)]

    def visit(left,done):
        if not left:
            yield done
            return
        _,p,opts=min((len(L),p,L) for p in left for L in [choices(p,done)])
        for I in opts:
            yield from visit(left-{p},done+[(p,I)])

    yield from visit(set(A),[])


@lru_cache(maxsize=None)
def frame_data(A):
    """For each system of quadrants and each frame, admissible poles
    of a winner before excluding the pole choices themselves."""
    result=[]
    for assignment in systems(A):
        possible_winners=[]
        for t in F:
            R=set()
            for i,(x,_,p) in enumerate(t):
                if good(x,assignment) and all(j==i or q not in A or good(w,assignment)
                                              for j,(_,w,q) in enumerate(t)):
                    R.add(p)
            possible_winners.append(R)
        result.append(possible_winners)
    return result


def safe_masks(P):
    masks=set()
    for S in seeds(P):
        A=tuple(sorted(set(P)-S))
        for row in frame_data(A):
            m=sum(1<<j for j,R in enumerate(row) if R-S)
            if m==4095:
                return [m]
            masks.add(m)
    return sorted(m for m in masks if not any(t!=m and (t&m)==m for t in masks))


def main():
    emit=sys.argv[1:]==["--masks"]
    assert emit or len(sys.argv)==1
    for n in range(14):
        shapes=universal=uncovered=0
        low=13
        for P in combinations(Y,n):
            if P!=least(P):
                continue
            shapes+=1
            L=safe_masks(P)
            if emit:
                print(mask(P),len(L),*L)
            if 4095 in L:
                universal+=1
                continue
            for fs in range(4096):
                if all((t&fs)!=fs for t in L):
                    low=min(low,fs.bit_count())
                    uncovered+=1
        if not emit:
            print(n,shapes,universal,uncovered,low if uncovered else "-")


if __name__=="__main__":
    main()
