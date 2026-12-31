"""Exact rotation witnesses and separating forms for note 085c."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"islands"))
from island_sites import Caps, Real, bits, example, graph, rows
from cubic import seeds, system

D = 10**12
C = isqrt(D**2//2)
RT2 = isqrt(2*D**2)


def root3(x):
    a, b = 0, 3*D
    while b-a > 1:
        m = (a+b)//2
        if m**3 <= x:
            a = m
        else:
            b = m
    assert a**3 <= x < (a+1)**3
    return a


def data(name):
    if name == "cubic":
        G, B, _ = system()
        p, q = root3(2*D**3), root3(4*D**3)
        def approx(x):
            a, b, d = x
            assert abs(b)+abs(d) <= 1
            return a*D+b*p+d*q
        vectors = [tuple(map(approx, v[-i:]+v[:-i])) for v in seeds.values() for i in range(3)]
    else:
        G, B, _ = graph(name)
        def approx(t):
            return (0,D,RT2,2*D)[abs(t)] * (-1 if t < 0 else 1)
        vectors = [tuple(map(approx, v)) for v in sorted(example(name))]
    assert len(vectors) == len(G)
    return G, B, {1<<i: v for i,v in enumerate(vectors)}


def dot(p,q):
    return sum(a*b for a,b in zip(p,q))


def mul(x,r):
    return tuple(a*r for a in x)


@lru_cache(None)
def norm(x):
    return isqrt(dot(x,x))


@lru_cache(None)
def sign(x,y):
    # Each vector has Euclidean error < 2.
    s = dot(x,y)
    assert abs(s) > 2*(norm(x)+norm(y)+4)
    return 1 if s > 0 else -1


def det(A):
    if not A:
        return 1
    return sum((-1)**j*t*det([r[:j]+r[j+1:] for r in A[1:]])
               for j,t in enumerate(A[0]) if t)


def triples(singles):
    order = sorted(singles)
    for i, a in enumerate(order):
        for b, c in combinations([u for u in order[:i] if not u&a],2):
            if not b&c:
                yield b, c, a


def orient(A, U, bases):
    # Use one sign per class, then determinant +1 on a fully assigned basis.
    V = {}
    for S in U:
        x = A[S & -S]
        for j in bits(S):
            V[j] = mul(A[j], sign(x,A[j]))
        if any(sign(V[j], V[k]) < 0 for j,k in combinations(bits(S),2)):
            return None
    F = next(F for F in bases if all(F&S for S in U))
    w = [V[F&S] for S in U]
    bound = max(norm(x) for x in w)+3
    z = det(w)
    assert abs(z) > 6*bound**2
    if z < 0:
        for j in bits(U[0]):
            V[j] = mul(V[j], -1)
    return [(i,V[j]) for i,S in enumerate(U) for j in bits(S)]


def axes(q):
    x,y,z,w = q
    l = dot(q,q)
    return [(l-2*(y*y+z*z), 2*(x*y+z*w), 2*(x*z-y*w)),
            (2*(x*y-z*w), l-2*(x*x+z*z), 2*(y*z+x*w)),
            (2*(x*z+y*w), 2*(y*z-x*w), l-2*(x*x+y*y))]


def witness(labels, data):
    q = list(map(int,data))
    a = axes(q)
    l = dot(q,q)
    assert l > 0 and det(a) == l**3
    for i in range(3):
        for j in range(3):
            assert dot(a[i],a[j]) == l*l*(i==j)
    for i,x in labels:
        z = dot(x,a[i])-2*l
        assert z > 0 and 2*z*z > ((norm(x)+3)*l)**2


def reject(labels, data):
    weights = []
    for v in data:
        j,s = map(int,v.split("/"))
        i,x = labels[j]
        b = norm(x)
        assert s > 0 and b > 2
        weights.append((i,x,s*D**2//b))

    def form(q):
        a = axes(q)
        return sum(s*((C*(norm(x)-2)-2*D)*dot(q,q)-D*dot(a[i],x))
                   for i,x,s in weights)

    E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    A = [[form(tuple(a+b for a,b in zip(p,q)))-form(p)-form(q) for q in E] for p in E]
    for k in range(1,5):
        assert det([r[:k] for r in A[:k]]) > 0
    return len({i for i,x,s in weights})


def peres_obstruction(caps, labels, indices, data):
    # Test (6) exactly with one vector from each class.
    J = list(map(int,data))
    assert [labels[j][0] for j in J] == [0,1,2]
    a,b,d = [indices[j] for j in J]
    # The squares and the product do not depend on sign choices.
    x,y,z = caps.dp[a,b], caps.dp[b,d], caps.dp[a,d]
    m = caps.m
    L = x*x+y*y+z*z
    dsq = m*(m*m-L)+Real([(1,2)])*x*y*z
    v = [labels[j][1] for j in J]
    D0 = det(v)
    assert abs(D0) > 6*(max(norm(x) for x in v)+3)**2
    if D0 < 0:
        assert (Real([(1,4)])*L-Real([(1,3)])*m*m).sign() == 0
        assert (Real([(1,6)])*dsq-m*m*m).sign() == 0
        return "strict"
    assert (Real([(1,16)])*L-Real([(1,27),(2,12)])*m*m).sign() == 0
    assert (Real([(1,64)])*dsq-Real([(1,6),(2,-4)])*m*m*m).sign() == 0
    return "equal"


def check(name):
    G,B,X = data(name)
    assert not any(rows(G,B)) and all(any(b&j for b in B) for j in G)
    U = {s:f for f in B for s in rows(G,[b for b in B if b != f])}
    assert all(not s&f for s,f in U.items())
    out, patterns, support = Counter(), Counter(), Counter()
    if name == "peres33":
        caps = Caps(name)
        pairs = iter((HERE/"pairs.txt").read_text().splitlines())
    with (HERE/(name+".txt")).open() as f:
        for L in triples(U):
            labels = orient(X,L,B)
            if labels is None:
                out["sign"] += 1
                continue
            t,*v = next(f).split()
            if t == "s":
                assert name == "cubic" and len(v) <= 4
                support[len(v),reject(labels,v)] += 1
                out["bound"] += 1
                continue
            if t == "d":
                assert name == "peres33"
                indices = [j for S in L for j in bits(S)]
                out[peres_obstruction(caps,labels,indices,v)] += 1
                for i in range(3):
                    tag,*q = next(pairs).split()
                    assert tag == "r"
                    witness([(j,x) for j,x in labels if j != i],q)
                continue
            assert t == "r"
            witness(labels,v)
            out["yes"] += 1
            F = [U[s] for s in L]
            assert len(set(F)) == 3
            gaps = [j for j in G if not sum(L)&j]
            common = sum(bool(a&b) for a,b in combinations(F,2))
            edges = sum(bool(G[a]&b) for a,b in combinations(gaps,2))
            patterns[len(gaps),common,edges] += 1
        assert not list(f)
    if name == "peres33":
        assert not list(pairs)
    print(name,len(B),len(U),out,patterns,support)
    assert (len(U),out) == {
        "ck31": (66, {"yes":48}),
        "peres33": (200, {"sign":1024, "yes":128, "strict":24, "equal":8}),
        "cubic": (1096, {"sign":6325, "yes":254, "bound":225})
    }[name]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    for name in ("ck31","peres33","cubic"):
        check(name)
