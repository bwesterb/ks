"""056bp47. Four stars across two orthogonal pairs in one plane."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile

import repeated_outside as ro
from repeated_nine import closed, moving, roots
from thirty_one_graphs import bits, canonical


def blocks():
    # Order ascending on the first triple and on the second pair.
    for e in product((-1, 0, 1), repeat=6):
        E = [(i//2, i%2, a) for i,a in enumerate(e) if a]
        if len(E) > 4:
            continue

        def ok(u, v):
            i,j,d = u
            k,l,f = v
            # y_j - x_i = d times the positive step size.
            if i == k and j < l and d >= f:
                return False
            if j == l and i < k and d <= f:
                return False
            if i < k and j > l and d <= f:
                return False
            return True

        if all(ok(u,v) for u,v in combinations(E,2)):
            yield tuple(E)


def combine(t):
    # The ten wings have offsets X=0, Y=3, C=6, D=8.
    # An edge says sign * z[j] - z[i] = d lambda + f mu.
    a,b,c,d = t
    for i,j,z in a:
        yield i,6+j,1,z,0
    for i,j,z in b:
        yield i,9-j,-1,0,z
    for i,j,z in c:
        yield 3+i,6+j,1,0,z
    for i,j,z in d:
        yield 3+i,8+j,1,z,0


def check(t):
    G = [[] for _ in range(10)]
    for i,j,s,d,f in combine(t):
        G[i].append((j,s,s*d,s*f))
        G[j].append((i,s,-d,-f))
    pinned = {}
    P = {}
    R = []
    for i in range(10):
        if i in P:
            continue
        # P[j] = i,h,a,b means z[j] = h z[i] + a lambda + b mu.
        P[i] = (i,1,0,0)
        q = [i]
        for j in q:
            _,h,a,b = P[j]
            for k,s,c,d in G[j]:
                r,u,v = s*h,s*a+c,s*b+d
                if k not in P:
                    P[k] = (i,r,u,v)
                    q.append(k)
                    continue
                _,w,m,n = P[k]
                if r == w:
                    R.append((m-u,n-v))
                else:
                    # 2 z[i] = p[0] lambda + p[1] mu.
                    p = (m-u)*r,(n-v)*r
                    if i in pinned:
                        aa,bb = pinned[i]
                        R.append((p[0]-aa,p[1]-bb))
                    else:
                        pinned[i] = p
    ratios = {F(-b,a) if a else F(0) for a,b in R if a or b}
    if len(ratios) > 1 or any(r<=0 for r in ratios):
        return
    r, = ratios
    A,B = r.numerator,r.denominator
    Z = []
    for i in range(10):
        k,h,a,b = P[i]
        p,q = pinned.get(k,(0,0))
        v = (2*a+h*p)*A + (2*b+h*q)*B
        Z.append((None,0,v) if k in pinned else (k,h,v))
    for i in (0,1,3,4,6,8):
        if Z[i][:2] == Z[i+1][:2] and Z[i][2] >= Z[i+1][2]:
            return
    # Also require the absence of all omitted contacts.
    E = set(combine(t))
    choices = tuple(product(range(3),range(2),(-1,1)))
    for i,j,s,d,f in combine([choices]*4):
        k,h,x = Z[i]
        l,p,y = Z[j]
        if k == l and h == s*p and s*y-x == 2*(d*A+f*B) and (i,j,s,d,f) not in E:
            return
    return A,B,Z


def graph(t):
    g = [0]*25

    def add(i,j):
        assert i != j
        g[i] |= 1<<j
        g[j] |= 1<<i

    marks = [1]*3+[2]*3+[3]*2+[4]*2
    for b in [(0,1,2),(0,3,4)]+[(r,5+2*i,6+2*i) for i,r in enumerate(marks)]:
        for i,j in combinations(b,2):
            add(i,j)
    for i,j,s,d,f in combine(t):
        add(5+2*i+int(d+f==-1),5+2*j+int((d+f)*s==1))
    return tuple(g)


def cases(k):
    B = defaultdict(list)
    for b in blocks():
        B[len(b)].append(b)
    assert [len(B[i]) for i in range(5)] == [1,12,24,12,1]
    result = defaultdict(list)
    for n in product(range(5),repeat=4):
        if sum(n) != k:
            continue
        for t in product(*(B[i] for i in n)):
            z = check(t)
            if z:
                g = graph(t)
                result[canonical(g)].append((g,z))
    return result


def parametric(z):
    # Scaled coordinates (x,y,a+b r) in metric diag(r,r,1), r > 0.
    A,B,Z = z
    assert A == B == 1
    V = [(0,0,1,0),(1,0,0,0),(0,1,0,0),(1,1,0,0),(-1,1,0,0)]
    for basis,(k,s,u) in zip((1,1,1,2,2,2,3,3,4,4),Z,strict=True):
        assert k == 0 and abs(s) == 1
        x,y = V[basis][:2]
        v = u + 2*(basis>=3)
        assert not v%4
        p = F(2)**(v//4)
        q = -F(x*x+y*y)/p
        if s < 0:
            V.extend([(-y,x,p,0),(-y,x,0,q)])
        else:
            V.extend([(-y,x,0,p),(-y,x,q,0)])
    return V


def possible(g,z):
    V = parametric(z)
    @lru_cache(None)
    def matches(r):
        P = [(x,y,a+b*r) for x,y,a,b in V]
        for i,j in combinations(range(len(g)),2):
            x,y,z = P[i]
            u,v,w = P[j]
            if (r*(x*u+y*v)+z*w == 0) != bool(g[i]>>j&1):
                return False
            if x*v == y*u and y*w == z*v and x*w == z*u:
                return False
        return True

    S = set()
    for i,j in combinations(range(len(g)),2):
        if g[i]&g[j]:
            continue
        X,Y = V[i],V[j]
        forced = 0
        at = defaultdict(int)
        for k,Z in enumerate(V):
            # The determinant is a + b r.
            def det(t):
                return sum((X[u]*Y[v]-Y[u]*X[v])*Z[w]
                           for u,v,w in [(0,1,t),(1,t,0),(t,0,1)])
            a,b = det(2),det(3)
            if not (a or b):
                forced |= 1<<k
            if a*b < 0:
                at[-F(a,b)] |= 1<<k
        S.add(forced)
        for r,extra in at.items():
            if not matches(r):
                continue
            h = forced|extra
            # A support cannot contain two vertices having
            # another common normal in the old graph.
            if not any(g[a]&g[b] for a,b in combinations(bits(h),2)):
                S.add(h)
    return S


def isomorphism(g,h):
    p = {}
    def go():
        if len(p) == len(g):
            return dict(p)
        def eligible(i):
            for j in range(len(h)):
                if j in p.values() or g[i].bit_count()!=h[j].bit_count():
                    continue
                if all((g[i]>>k&1)==(h[j]>>v&1) for k,v in p.items()):
                    yield j
        def row(i):
            c = list(eligible(i))
            return len(c),i,c
        _,i,c = min(row(i) for i in range(len(g)) if i not in p)
        for j in c:
            p[i] = j
            z = go()
            del p[i]
            if z:
                return z
    q = go()
    assert q and sorted(q.values()) == list(range(len(g)))
    assert all(h[q[i]] == sum(1<<q[j] for j in bits(g[i])) for i in q)
    return q


def generic(i,G,T,out):
    U = set()
    for g,z in T:
        p = isomorphism(g,G)
        for s in possible(g,z):
            U.add(sum(1<<p[j] for j in bits(s)))
    S = sorted(U)
    assert all(2<=s.bit_count()<=9 for s in S)
    C = ro.palette(G)
    q = len(G)
    assert 0 < len(C) <= 192
    assert q+len(S)+1 < 288
    args = [31-q,1,10,10,1]
    for b in (False,True):
        for k in range(2,11):
            args.append(sum(any(G[i]&s for i in bits(s))==b and
                            s.bit_count()>=k for s in S))
    print(i,q,len(C),len(S),0,16007,(1<<q)-1,file=out)
    print(*G,file=out)
    print(*C,file=out)
    print(*S,file=out)
    print(1,1,1,file=out)
    for _ in range(q+len(S)):
        print(0,0,0,file=out)
    print(*([1]*(q+len(S)+1)),file=out)
    print(1,file=out)
    print(*range(q+len(S)+1),file=out)
    print('supports',Counter(s.bit_count() for s in S))
    return args


def ck_graph():
    f = Path(ro.__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
    V = [tuple(map(int,s.split())) for s in f.read_text().splitlines()[1:]]
    assert len(V)==31 and all(len(v)==6 and not any(v[1::2]) for v in V)
    return canonical(tuple(sum(1<<j for j,y in enumerate(V)
                               if not sum(a*b for a,b in zip(x,y))) for x in V))


def test(i,G,T,gen,fixed,moving_test,ck):
    order = max(closed(G,u) for u in roots(G))[0]
    special = order == len(G) and any(t[1][2][0][0] is not None for t in T)
    with tempfile.TemporaryFile(mode='w+') as out:
        if special:
            kind = 'variable'
            args = generic(i,G,T,out)
        else:
            z, = moving(G)
            free = None in z[1]
            kind = 'pair' if free else 'fixed'
            args = (ro.emit_free if free else ro.emit)(i,G,z,out)
        out.flush()
        p = subprocess.run([gen,*map(str,args)],stdout=out,stderr=subprocess.PIPE,
                           check=True,text=True)
        shapes = sum(int(l.split()[-1]) for l in p.stderr.splitlines())
        out.seek(0)
        lines = [next(out) for _ in range(4)]
        S = [1<<j for j in range(len(G))]+[0]+list(map(int,lines[3].split()))
        out.seek(0)
        exe = fixed if kind == 'fixed' else moving_test
        r = subprocess.run([exe],stdin=out,capture_output=True,text=True,check=True)
    msg = r.stderr.splitlines()[-1]
    print(i,kind,msg,flush=True)
    counts = tuple(map(int,msg.split()[:-1]))
    assert shapes == counts[0] and len(r.stdout.splitlines()) == counts[-1]
    for line in r.stdout.splitlines():
        a = list(map(int,line.split()))
        n = a[0]
        assert n == 6 and len(a) == 1+2*n
        Q = list(G)
        for k,(x,j) in enumerate(zip(a[1:n+1],a[n+1:],strict=True)):
            Q.append((x<<25)|S[j])
            for y in bits(S[j]):
                Q[y] |= 1<<(25+k)
        assert canonical(tuple(Q)) == ck
    return kind,counts


def main(gen,fixed,moving_test):
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    ck = ck_graph()
    for k in (16,15,14,13):
        d = cases(k)
        print('k',k,'signatures',sum(map(len,d.values())),'graphs',len(d))
        kinds = Counter()
        tot = []
        for i,G in enumerate(sorted(d)):
            kind,counts = test(i,G,d[G],gen,fixed,moving_test,ck)
            kinds[kind] += 1
            if k < 16:
                assert counts[-1] == 0
            tot.append(counts)
        print('total',k,kinds,*map(sum,zip(*tot)),flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
