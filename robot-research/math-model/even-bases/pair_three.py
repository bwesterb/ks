"""Generate necessary partial graphs for three added rays on a 28-ray support."""
from itertools import combinations
import sys
from binary_pair import graph
from singleton_obstructions import Extension, add, encode, indices

N=28


def signed(line):
    s,t = line.split()
    assert len(t)==N*(N-1)//2 and ord(s[0])-63==N
    g,_ = graph(s)
    missing = [f'{i},{j}' for i in range(N) for j in range(i)
               if t[i*(i-1)//2+j] in '?0' and j not in g[i]]
    return t, Extension(' '.join([s]+missing))


def complete(e,t):
    # At least one new vertex is the normal to an old pair.
    for i,j in e.pairs:
        if {i,j}=={0,1}:
            continue
        h = add(e.initial,[(i,j),(i,N),(j,N)])
        if h is not None:
            yield encode(h)


def triangle(e,t):
    # Find one colouring valid on the actual old graph. For a chosen
    # candidate either three of its selected rays contact the new
    # triangle, or a further old obstruction excludes this candidate.
    def visit(h,q):
        if q in e.visited:
            return
        e.visited.add(q)
        best = None
        for c in e.old:
            if any(z&q==z for z in e.block[c]):
                continue
            opts = {}
            for z in e.block[c]:
                u = z&~q
                g = add(h,[e.pairs[j] for j in indices(u)])
                if g is not None:
                    opts[u] = g
            if best is None or len(opts)<len(best[1]):
                best = c,opts
            if not opts:
                break
        if best is None:
            return
        c,opts = best
        for i,j,k in combinations(indices(c),3):
            edges = [(i,N),(j,N+1),(k,N+2),(N,N+1),(N,N+2),(N+1,N+2)]
            g = add(h[:N]+[0]*3,edges)
            if g is not None:
                yield encode(g)
        for u,g in opts.items():
            yield from visit(g,q|u)

    yield from visit(e.initial,0)


def path(e,t):
    # Bases a,y,z and b,z,w, with a,b old. The middle z is
    # perpendicular to a,b. The end y is the projection of b onto
    # the plane normal to a, and vice versa for w.
    g = e.initial[:N]
    D = [[1]*N for _ in range(N)]
    P = [1<<i for i in range(N)]
    L = [0]*N
    U = [0]*N
    bases = [[] for _ in range(N)]
    for i in range(N):
        for j in range(i):
            d = '-0+?'.index(t[i*(i-1)//2+j])-1
            D[i][j] = D[j][i] = d
            if d:
                f = {1:P,-1:L,2:U}[d]
                f[i] |= 1<<j
                f[j] |= 1<<i
            if g[i]>>j&1:
                for k in indices(g[i]&g[j]&((1<<j)-1)):
                    bases[i].append((j,k))
                    bases[j].append((k,i))
                    bases[k].append((i,j))
    # Other possible neighbours of a new ray already touching i.
    allowed = [sum(1<<j for j in range(N)
                   if i!=j and not g[i]>>j&1 and not g[i]&g[j]) for i in range(N)]

    def coplanar(i,j,k):
        # A nontrivial relation has three nonzero coefficients.
        # Test all possible signs against each known column.
        u = U[i]|U[j]|U[k]
        for a,b in [(P[j],L[j]),(L[j],P[j])]:
            for c,d in [(P[k],L[k]),(L[k],P[k])]:
                if not ((P[i]|a|c)^(L[i]|b|d))&~u:
                    return True
        return False

    def middle(a,b):
        z = (1<<a)|(1<<b)
        for j in indices(allowed[a]&allowed[b]):
            if coplanar(a,b,j):
                z |= 1<<j
        return z

    def end(a,b):
        y = 1<<a
        for k in indices(allowed[a]&~(1<<b)):
            # D_bk = D_ab D_ak, all three nonzero. In every
            # old basis a,x,r the two projected terms cancel.
            u = D[a][b]*D[a][k]*D[b][k]
            if not u or u==-1:
                continue
            for x,r in bases[a]:
                v = D[x][b]*D[x][k]
                w = D[r][b]*D[r][k]
                if abs(v)<=1 and abs(w)<=1 and v!=-w:
                    break
            else:
                y |= 1<<k
        return y

    safe = [q for q in e.old if not e.block[q]]
    for a,b in combinations(range(N),2):
        if not (allowed[a]>>b&1):
            continue
        if any((c>>a&1) and (c>>b&1) for c in safe):
            continue
        z = middle(a,b)
        y,w = end(a,b),end(b,a)
        if not (y^(1<<a)) or not (w^(1<<b)):
            continue
        # Try z=1 or z=0 over a colouring safe against all old additions.
        if any((not c&z) or (((c>>a&1) or not c&y) and
                              ((c>>b&1) or not c&w)) for c in safe):
            continue
        edges = [(N,N+1),(N+1,N+2),(N,a),(N+1,a),(N+1,b),(N+2,b)]
        h = add(g+[0]*3,edges)
        if h is not None:
            yield encode(h)


if __name__ == '__main__':
    assert __debug__
    stage, = sys.argv[1:]
    generate = {'complete':complete,'triangle':triangle,'path':path}[stage]
    seen = set()
    for line in sys.stdin:
        t,e = signed(line)
        for s in generate(e,t):
            if (s,t) not in seen:
                seen.add((s,t))
                print(s,t)
    print(stage,len(seen),file=sys.stderr)
