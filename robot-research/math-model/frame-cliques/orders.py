"""Sign and strict log tests for 057f. Pipe in the output of frames.cpp."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt, lcm
import sys


def full_signs():
    for z in range(512):
        A = [[1 if z>>(3*i+j)&1 else -1 for j in range(3)] for i in range(3)]
        if all(len({A[i][k]*A[j][k] for k in range(3)})==2
               for i,j in combinations(range(3),2)):
            yield A


FULL = list(full_signs())
assert len(FULL)==192


@lru_cache(None)
def signs(k):
    if k>=432:
        return FULL[k-432]
    assert 0<=k<288
    i,j,z = k//96,k//32%3,k%32
    A = [[0,1,1],[1,1,-1],[1,-1,1]]
    A[0],A[i] = A[i],A[0]
    for row in A:
        row[0],row[j] = row[j],row[0]
    for u,v in product(range(3),repeat=2):
        if ((z>>u)^(z>>(v+3)))&1:
            A[u][v] *= -1
    return A


def matrices(s,M):
    """Signed frame changes. W maps nonzeros to sums of log variables."""
    n = isqrt(len(s))
    W,F = {},{}
    d = 0
    pairs = list(combinations(range(n),2))
    assert n*n==len(s) and len(M)==len(pairs)
    for (a,b),k in zip(pairs,M):
        if s[n*a+b]=='.':
            assert k>=432
            R = {(u,v):(d+3*u+v,) for u,v in product(range(3),repeat=2)}
            d += 9
        else:
            assert k<288
            i,j = int(s[n*a+b]),int(s[n*b+a])
            p = [u for u in range(3) if u!=i]
            q = [v for v in range(3) if v!=j]
            R = {}
            for u in range(2):
                R[p[u],j] = (d+u,)
                R[i,q[u]] = (d+2+u,)
            for u,v in product(range(2),repeat=2):
                R[p[u],q[v]] = (d+1-u,d+3-v)
            d += 4
        W[a,b] = R
        W[b,a] = {(v,u):t for (u,v),t in R.items()}
        F[a,b] = signs(k)
        F[b,a] = tuple(zip(*F[a,b]))
        assert set(R)=={(u,v) for u,v in product(range(3),repeat=2)
                        if F[a,b][u][v]}
    return n,d,W,F


def constraints(s,M):
    n,d,W,F = matrices(s,M)
    E,L = set(),set()
    for a,b,c in permutations(range(n),3):
        if a>c:
            continue
        for i,j in product(range(3),repeat=2):
            terms = [(F[a,b][i][k]*F[b,c][k][j], W[a,b][i,k]+W[b,c][k,j])
                     for k in range(3) if (i,k) in W[a,b] and (k,j) in W[b,c]]
            if (i,j) in W[a,c]:
                terms.append((-F[a,c][i][j],W[a,c][i,j]))
            plus = [z for t,z in terms if t>0]
            minus = [z for t,z in terms if t<0]
            if len(plus)>len(minus):
                plus,minus = minus,plus
            if not plus:
                assert not minus
                continue
            if len(plus)>1:
                continue
            for z in minus:
                # The sole term on the positive side has magnitude at
                # least that of z. The inequality is strict for a sum.
                row = [0]*d
                for k in z:
                    row[k] += 1
                for k in plus[0]:
                    row[k] -= 1
                (E if len(minus)==1 else L).add(tuple(row))
    return d,E,L


def quotient(d,E,reverse):
    """Express variables in free coordinates up to one positive scale."""
    B = list(sorted(E))
    pivots = []
    for i in (reversed(range(d)) if reverse else range(d)):
        t = len(pivots)
        k = next((k for k in range(t,len(B)) if B[k][i]),None)
        if k is None:
            continue
        B[t],B[k] = B[k],B[t]
        P = B[t] if B[t][i]>0 else [-x for x in B[t]]
        for j,X in enumerate(B):
            if j==t or not X[i]:
                continue
            Y = [x*P[i]-p*X[i] for x,p in zip(X,P)]
            h = gcd(*Y)
            if h and (min(Y)>=0 or max(Y)<=0):
                return None
            B[j] = [y//h for y in Y] if h>1 else Y
        pivots.append(i)
    free = [i for i in range(d) if i not in pivots]
    D = lcm(*(B[i][k] for i,k in enumerate(pivots)))
    Q = [[D*(i==k) for i in free] for k in range(d)]
    for i,k in enumerate(pivots):
        Q[k] = [-B[i][j]*D//B[i][k] for j in free]
    assert all(not any(sum(x*Q[i][j] for i,x in enumerate(row) if x)
                           for j in range(len(free))) for row in E)
    return Q


def project(row,Q):
    nz = [(c,Q[i]) for i,c in enumerate(row) if c]
    return [sum(c*r[k] for c,r in nz) for k in range(len(Q[0]))]


def primitive(row):
    h = gcd(*row)
    assert h
    return tuple(x//h for x in row)


def opposite(row):
    return tuple(-x for x in row)


def difference(x,y):
    return [u-v for u,v in zip(x,y)]


def propagate(d,E,L,reverse):
    # Every consecutive pair of variables in a contact has complementary
    # squared magnitudes. The noncontact block, if present, comes last.
    c = d if d==60 else 80
    while True:
        Q = quotient(d,E,reverse)
        if Q is None or any(not row or max(row)<=0 for row in Q):
            return None
        ref = {}
        added = False
        for i in range(c):
            j = ref.setdefault(tuple(Q[i]),i)
            if Q[i^1]!=Q[j^1]:
                row = [0]*d
                row[i^1],row[j^1] = 1,-1
                E.add(tuple(row))
                added = True
        if not added:
            break

    # Store necessary strict inequalities in free coordinates.
    forced = set()
    for x in L:
        Y = project(x,Q)
        if max(Y)<=0:
            return None
        if min(Y)>=0:
            continue
        r = primitive(Y)
        if opposite(r) in forced:
            return None
        forced.add(r)

    def above(a):
        if min(a)>=0:
            return 1
        if max(a)<=0:
            return -1
        r = primitive(a)
        return int(r in forced)-int(opposite(r) in forced)

    # A strict comparison reverses on taking complements. Check cycles.
    rel = [0]*c
    for i,j in combinations(range(c),2):
        if Q[i]==Q[j]:
            continue
        z = above(difference(Q[i],Q[j]))
        if z:
            if z<0:
                i,j = j,i
            rel[i] |= 1<<j
            rel[j^1] |= 1<<(i^1)
    for k in range(c):
        for i in range(c):
            if rel[i]>>k&1:
                rel[i] |= rel[k]
    if any(rel[i]>>i&1 for i in range(c)):
        return None
    return Q


# Each line gives i,j, scale, and a positive combination of strict forms.
# Their combination equals scale times (cost[i]-cost[j]). If i=j this
# gives the final contradiction. Otherwise add the reverse comparison
# on the two complementary costs.
PROOFS = {
    '-000120-110201-210012-120120-201120-': [
        (0,0,1,[(3,2),(157,1),(315,2),(424,2),(491,1),(760,1)]),
    ],
    '-0011020-1122201-2211012-1200112-2201212-.01210.-': [
        (22,10,2,[(776,1),(1340,1)]),
        (21,9,1,[(322,1),(1377,1)]),
        (0,0,1,[(5,2),(776,4),(836,1),(1290,1),(1377,4),(1378,2)]),
    ],
    '-0011020-1122201-2212012-1200112-2201212-.01210.-': [
        (0,0,1,[(516,1),(840,1),(1371,1)]),
    ],
}


def certificate(s,Q,L):
    forms = Q+[project(row,Q) for row in sorted(L)]
    for i,j,scale,parts in PROOFS[s]:
        assert parts and scale>0 and all(w>0 for k,w in parts)
        left = [sum(w*forms[k][t] for k,w in parts) for t in range(len(Q[0]))]
        assert left==[scale*x for x in difference(Q[i],Q[j])]
        if i==j:
            return
        assert max(i,j)<80
        forms.append(difference(Q[j^1],Q[i^1]))
    raise AssertionError('missing final contradiction')


SEVEN = {
    '-0011020-1122201-2210012-1200112-2201212-.01110.-',
    '-0011020-1122201-2210012-1200112-2201212-.01120.-',
}


def run(n):
    codes,signed,assignments = set(),set(),0
    left = set()
    near = set()
    for line in sys.stdin:
        if line.startswith('#'):
            s = line.split()[1]
            assert s not in codes and len(s)==n*n
            codes.add(s)
            continue
        assignments += 1
        signed.add(s)
        M = tuple(map(int,line.split()))
        d,E,L = constraints(s,M)
        assert d==(60 if n==6 else 89)
        Q = propagate(d,E,L,True)
        if Q is None or propagate(d,E,L,False) is None:
            continue
        if s in PROOFS:
            certificate(s,Q,L)
            continue
        left.add(s)
        if n==7:
            near.add((s,M))
    sizes = len(codes),len(signed),assignments,len(left)
    print(n,'bases, counts',sizes,file=sys.stderr)
    assert sizes==((186,186,194,85) if n==6 else (1450,517,605,2))
    if n==7:
        assert left==SEVEN and len(near)==2
        for s,M in sorted(near):
            print(s,*M)
    else:
        print(*sorted(left),sep='\n')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    assert sys.argv[1] in ('6','7')
    run(int(sys.argv[1]))
