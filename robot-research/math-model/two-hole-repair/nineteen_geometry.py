"""107zz. Resolve the 107zy candidates and project after two prescribed choices."""
from itertools import combinations
from collections import Counter

import sympy as sp
from sympy.polys.rings import ring

from nineteen_available import examples, lists
from nineteen import X, Y, Z, T, x, y, norm, dot, factors, initial, steps, isos
from project_pair import selections, nine_small

R, u = ring('z',sp.QQ)
seeds = dict(A=(18,13,15,12), B=(14,12,13,0), C=(5,10,12,14),
             D=(14,15,3,5), E=(0,9,8,6), F=(18,17,14,1), G=(13,1,3,16))


def equations(A,s):
    assert [(i,j) for i,j in combinations(range(4),2) if s[i] in A[s[j]]] == [(0,1),(0,2)]
    P = initial(s,False)
    E = []
    for v,i,j,extra in steps(A,s,False):
        assert A[v] & P.keys() == {i,j,*extra}
        P[v] = norm(P[i],P[j],x,y)
        assert P[v]
        for k in extra:
            p = dot(P[v],P[k],x,y)
            if p:
                E.append(factors(p))
    assert len(P) == len(A)
    return P,E


def ideal(A,s):
    P,E = equations(A,s)
    J = sp.groebner(E+[T*X*Y*(Y+Z)-1],T,X,Y,Z,domain=sp.QQ)
    a,b,h = [j for j in J if not j.has(T)]
    xx,yy = sp.expand(X-a),sp.expand(Y-b)
    assert (xx.free_symbols | yy.free_symbols) <= {Z} and h.free_symbols == {Z}
    return P,xx,yy,h


def sign(f,a,b):
    # Horner with rational interval bounds on the given isolating interval.
    lo = hi = 0
    for c in sp.Poly(f,Z,domain=sp.QQ).all_coeffs():
        t = [p*q for p in (lo,hi) for q in (a,b)]
        lo,hi = c+min(t),c+max(t)
    assert lo > 0 or hi < 0
    return '+' if lo > 0 else '-'


def placements(tag):
    w,A = examples()[tag]
    P,xx,yy,poly = ideal(A,seeds[tag])
    for h,e in sp.factor_list(poly)[1]:
        assert e == 1
        H = R.from_expr(h)

        def val(p):
            return R.from_expr(sp.expand(p)) % H

        m = [val(xx),val(yy),R.one]
        inverse = [m[1],m[0],m[0]*m[1] % H]

        def normal(a,b):
            return tuple(((a[j-2]*b[j-1]-a[j-1]*b[j-2])*inverse[j]) % H for j in range(3))

        def inner(a,b):
            return sum((a[j]*b[j]*m[j] for j in range(3)),R.zero) % H

        def zero(v):
            return all(not p for p in v)

        V = [tuple(val(f.as_expr().subs({X:xx,Y:yy})) for f in P[j]) for j in range(19)]
        signs = []
        for (a,b),mult in sp.intervals(h,eps=sp.Rational(1,1000000)):
            assert mult == 1
            signs.append(sign(xx,a,b)+sign(yy,a,b))
        print(tag,h,signs)
        assert signs.count('++') == (1 if tag == 'D' else 2)
        assert (len(signs) < H.degree() or any('-' in t for t in signs))
        assert not any(zero(v) for v in V)
        assert not any(zero(normal(a,b)) for a,b in combinations(V,2))
        wrong = [(j,k) for j,k in combinations(range(19),2)
                 if (not inner(V[j],V[k])) != (j in A[k])]
        if tag == 'F':
            assert wrong == [(7,17)] and 17 not in A[7]
            continue
        assert not wrong
        yield w,A,V,normal,inner,zero


def automorphisms(tag,entry):
    w,A,V,N,Q,zero = entry
    perms = [p for p in isos(A,A) if all(w[j] == w[v] for j,v in enumerate(p))]

    def product(k,m):
        # Third entry of the diagonal metric is 1. This reduces k*m modulo h.
        return Q((0,0,k),(0,0,m))

    def numerator(j,k):
        return product(Q(V[j],V[k]),Q(V[j],V[k]))

    def denominator(j,k):
        return product(Q(V[j],V[j]),Q(V[k],V[k]))

    def same(p,j,k):
        return (product(numerator(j,k),denominator(p[j],p[k])) ==
                product(numerator(p[j],p[k]),denominator(j,k)))

    a,b,c,d = seeds[tag]
    fixed = [p for p in perms if all(same(p,j,k) for j,k in [(b,c),(a,d),(b,d),(c,d)])]
    assert len(perms) == (2 if tag == 'G' else 1)
    assert len(fixed) == 1


def project(entry):
    w,A,V,N,Q,zero = entry
    stats = Counter()
    for T,P,S in lists(w,A):
        assert (len(T),len(P),len(S)) == (5,3,1)
        M = [N(V[p],V[q]) for p,q in P]
        s = V[S[0]]
        assert Q(N(M[0],M[1]),M[2])
        previous = stats['valid']
        for k in range(3):
            stats['trials'] += 1
            x = N(M[k-1],M[k-2])
            p = N(s,x)
            q = N(s,p)
            y = N(M[k],q)
            D = V+M+[p,q,x,y]
            assert all(not zero(v) for v in D)
            if not Q(x,y) or any(not Q(x,v) or not Q(y,v) for v in V):
                continue
            assert not any(zero(N(a,b)) for a,b in combinations(D,2))
            adj = [set() for _ in D]
            for a,b in combinations(range(len(D)),2):
                if not Q(D[a],D[b]):
                    adj[a].add(b)
                    adj[b].add(a)
            L = [t for t in combinations(range(24),3) if all(a in adj[b] for a,b in combinations(t,2))]
            assert len(L) == 9 and set().union(*map(set,L)) == set(range(24))
            assert adj[24] | adj[25] == set(range(19,24))
            stats['valid'] += 1
            proj = [N(y,v) for v in D[:25]]
            old = stats['passing']
            for pick in selections(adj,L,{24}):
                assert all(len(pick.intersection(t)) == 1 for t in L)
                assert all(pick.isdisjoint(adj[j]) for j in pick)
                assert all(Q(proj[a],proj[b]) for a,b in combinations(pick,2))
                stats['passing'] += 1
            assert stats['passing'] > old
        # Every list assignment occurs in at least one such configuration.
        assert stats['valid'] > previous
    print(dict(stats))
    return stats


def main():
    stats = Counter()
    for tag in seeds:
        count = 0
        for entry in placements(tag):
            count += 1
            w,A = entry[:2]
            masks = [sum(1<<j for j in row) for row in A]
            assert nine_small.wins(masks,w,(1<<19)-1,7)
            assert not nine_small.wins(masks,w,(1<<19)-1,8)
            automorphisms(tag,entry)
            stats.update(project(entry))
        assert count == {'D':2,'F':0}.get(tag,1)
    assert stats == Counter(trials=87,valid=85,passing=1806)


if __name__ == '__main__':
    main()
