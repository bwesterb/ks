"""057zk. The six remaining bases of two large stars."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SIX = range(6)
MAPS = tuple(permutations(SIX))


def moved(a, f):
    return tuple(sorted(f[i] for i in a))


def image(shape, f):
    return tuple(sorted(moved(a, f) for a in shape))


@lru_cache(None)
def skeleton():
    # Repeated rays among the six bases occur twice. The graph
    # joining intersecting bases is subcubic with girth at least five.
    rows = [set() for _ in range(10)]
    rows[0].add(())
    for d, group in enumerate(rows):
        for shape in group:
            link = [set() for _ in SIX]
            for i, j in shape:
                link[i].add(j)
                link[j].add(i)
            free = [i for i in SIX if len(link[i]) < 3]
            for i, j in combinations(free, 2):
                if i in link[j] or link[i] & link[j]:
                    continue
                if any(link[k] & link[j] for k in link[i]):
                    continue
                rows[d+1].add(min(image(shape+((i, j),), f) for f in MAPS))
    assert [len(row) for row in rows] == [1, 1, 2, 4, 5, 5, 2, 0, 0, 0]
    return tuple(sorted(row) for row in rows)


def rays(shape):
    deg = Counter(i for v in shape for i in v)
    return shape+tuple((i,) for i in SIX for _ in range(3-deg[i]))


def options(vertices):
    # For one centre choose at most two occurrences, at most one
    # per basis. A marked ray either occurs in one wing or is extra.
    single = sorted(set(vertices))
    yield ()
    for v in single:
        if len(v) <= 2:
            for wing in (0, 1):
                yield ((v, wing),)
    for v, w in combinations([v for v in single if len(v) == 1], 2):
        for x, y in product((0, 1), repeat=2):
            yield ((v, x), (w, y))


@lru_cache(None)
def markings(shape, lowx, lowy, swap):
    vertices = rays(shape)
    mult = Counter(vertices)
    group = [f for f in MAPS if image(shape, f) == shape]
    def move(a, f):
        return tuple(sorted((moved(v, f), w) for v, w in a))
    orbit = {a: tuple(move(a, f) for f in group) for a in options(vertices)}
    out = []
    for a in orbit:
        if len(a) < lowx or min(orbit[a]) < a:
            continue
        stab = [j for j, z in enumerate(orbit[a]) if a == z]
        used = {v for v, w in a}
        for b in orbit:
            if len(b) < lowy or any(orbit[b][j] < b for j in stab):
                continue
            if swap and min(zip(orbit[b], orbit[a])) < (a, b):
                continue
            if any(v in used and mult[v] < 2 for v, w in b):
                continue
            out.append((a, b))
    return out


def forms(p, q, dx, dy):
    # The centres' bases cover D different rays. A wing identification
    # uses just one of these rays again inside the six remaining bases.
    D = 2*(p+q)+2-dx*dy
    lowx = 2-dy
    lowy = 2-dx
    for extra, row in enumerate(skeleton()):
        if D+18-extra-4 > 30:
            continue
        for shape in row:
            for a, b in markings(shape, lowx, lowy, p == q and dx == dy):
                if p == 3 and any(w and len(v) == 2 for v, w in a+b):
                    # 056n excludes a third threefold ray on a wing.
                    continue
                N = D+18-extra-sum(w for v, w in a+b)
                if N > (28 if p == 3 else 30):
                    continue
                # At multiplicity T−9 the other nine bases have
                # at least 22 distinct rays by 056bm.
                if q == 3 and sum(w for v, w in a)+dx*dy < 23+2*p-N:
                    continue
                if p == 3 and sum(w for v, w in b)+dx*dy < 23+2*q-N:
                    continue
                if any(2*r+sum(1-w for v, w in z)+int(t and not h) > N-19
                       for r, h, z, t in ((p, dx, a, dy), (q, dy, b, dx))):
                    continue
                for m1 in range(1+int(sum(w for v, w in a) == 2)):
                    for m2 in range(1+int(sum(w for v, w in b) == 2)):
                        yield N, shape, a, b, m1, m2


def encode(p, q, dx, dy, N, shape, a, b, m1, m2):
    # First the rays from the six bases, then the new leaves.
    # Place h last before the two centres, when present.
    X, Y = N-2, N-1
    H = N-3 if dx or dy else -1
    vertices = rays(shape)
    n = k = len(vertices)
    extra = []
    bases = [tuple(j for j, v in enumerate(vertices) if i in v) for i in SIX]
    used = set()
    for x, r, z, together, h in ((X, p, a, m1, dx), (Y, q, b, m2, dy)):
        if h:
            bases.append((x, H, k))
            k += 1
        elif H != -1:
            extra.append((x, H))
        wing = []
        for v, w in z:
            i = next(i for i, t in enumerate(vertices) if v == t and i not in used)
            used.add(i)
            if w:
                wing.append(i)
            else:
                extra.append((x, i))
        if together:
            assert len(wing) == 2
            bases.append((x, *wing))
        else:
            for i in wing:
                bases.append((x, i, k))
                k += 1
        for _ in range(r-h-len(wing)+together):
            bases.append((x, k, k+1))
            k += 2
    assert k == X-(H != -1) and len(bases) == p+q+6
    adj = [0]*N
    for x, y in extra+[pair for f in bases for pair in combinations(f, 2)]:
        if adj[x] >> y & 1:
            return
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    if any((adj[x] & adj[y]).bit_count() > 1 for x, y in combinations(range(N), 2)):
        return
    if any(adj[x] & adj[y] for x, y in extra):
        return
    record = (N, n, p, q, dx, dy, len(extra), *sum(extra, ()), *sum(bases, ()))
    return ' '.join(map(str, record))+'\n'


def frames(line):
    # Complete the plane normal labels relative to axes x,a,h.
    N, n, p, q, dx, dy, ne, *d = map(int, line.split())
    X, Y = N-2, N-1
    H = N-3 if dx or dy else -1
    extra = {tuple(sorted(d[2*i:2*i+2])) for i in range(ne)}
    d = d[2*ne:]
    bases = [tuple(d[j:j+3]) for j in range(0, len(d), 3)]
    known = {tuple(sorted(e)) for b in bases for e in combinations(b, 2)}
    adj = [set() for _ in range(N)]
    for x, y in extra | known:
        adj[x].add(y)
        adj[y].add(x)
    # Prefer x without a basis through h, giving an unlisted frame.
    if dx and not dy:
        X, Y = Y, X
        dx, dy = dy, dx
    A = next(iter(adj[X] & adj[H])) if dx else None
    Z = next(iter(adj[Y] & adj[H])) if dy else None
    axes = {X: 1}
    if H >= 0:
        axes[H] = 3
    if A is not None:
        axes[A] = 2
        assert adj[A] == {H, X}
    planes = [None, adj[X]-set(axes), set(), {Y, Z}-{None}]
    if H >= 0:
        assert adj[H] == planes[3] | ({X, A}-{None})
    r = Counter(j for b in bases for j in b)
    s1 = sum(r[j]-(tuple(sorted((X, j))) in known) for j in planes[1])
    assert 1 <= s1 <= 2
    # At most one side per basis. A normal of label 2 cannot be
    # perpendicular to Y, and cannot share a basis with an x contact.
    free = [v for v in range(n) if v not in planes[1] and v not in adj[Y]
            and not (adj[v] & planes[1])]
    for k in range(int(dx), 1+(2 if dx else 2-s1)):
        for f in combinations(free, k):
            if dx and any(j in adj[i] or (adj[i] & adj[j]) for i, j in combinations(f, 2)):
                continue
            s2 = sum(r[j] for j in f)
            g = 6-s1-s2
            # At least two interior bases since every label 3 side
            # uses Y. With a missing axis at least four are needed.
            if s2 > 2 or g < (2 if dx else 4):
                continue
            planes[2] = set(f)
            interior = set(range(N))-set(axes)-set().union(*planes[1:])
            if len(interior) < 15:
                continue
            if any(x not in interior and y not in interior and
                   x not in axes and y not in axes for x, y in extra):
                continue
            pure, sides = [], []
            for b in bases:
                if set(b) & set(axes):
                    continue
                z = set(b)-interior
                if len(z) > 1:
                    break
                if not z:
                    pure.append(b)
                else:
                    t = z.pop()
                    sides.append((t, tuple(j for j in b if j != t)))
            else:
                assert len(pure) == g
                yield (N, Y, Z, bases, extra, adj, axes, planes.copy(), interior, pure, sides)


def signs(Y, Z, planes, adj, sides):
    fixed = {Y: 3}
    if Z is not None:
        fixed[Z] = -3
    used = {v for v, ij in sides}
    if used & planes[1]:
        fixed[min(used & planes[1])] = 1
    groups = []
    for j in (1, 2):
        done = set()
        for v in sorted(planes[j]):
            if v in done:
                continue
            mates = adj[v] & planes[j]
            assert len(mates) <= 1
            w = next(iter(mates), None)
            done.update((v, w))
            if w in fixed:
                v, w = w, v
            if v in fixed:
                choices = (fixed[v],)
            else:
                choices = (j, -j) if {v, w} & used else (j,)
            groups.append([{v: i, w: -i} if w is not None else {v: i} for i in choices])
    for combo in product(*groups):
        sig = fixed.copy()
        for c in combo:
            sig.update(c)
        yield sig


def word(label):
    pos = 1 | (1 << abs(label))
    return pos if label > 0 else 15 ^ pos


def records(rec):
    N, Y, Z, bases, extra, adj, axes, planes, I, pure, sides = rec
    interior = sorted(I)
    normals = sorted(set().union(*planes[1:]))
    angles = sorted(axes)
    order = interior+normals+angles
    assert sorted(order) == list(range(N))
    new = {v: i for i, v in enumerate(order)}
    must = sorted((new[x], new[y]) for x, y in extra if x not in axes and y not in axes)
    tail = (*(axes[i] for i in angles), *(new[i] for b in bases for i in b),
            len(must), *sum(must, ()))
    # Singleton interiors with no extra incident edge are interchangeable
    # within a basis in the current graph.
    twins = {}
    for b in bases:
        a = sorted(i for i in b if i in I and len(adj[i]) == 2)
        for v in a:
            twins[v] = a
    previous = {i: sorted(j for j in adj[i] & I) for i in I}
    for sig in signs(Y, Z, planes, adj, sides):
        # If all axes are present, an octant common to the interior
        # triples must be missed on a side of every label.
        common = 15 if len(axes) == 3 else 0
        for j in range(1, 4):
            missed = 0
            for v, ij in sides:
                if v in planes[j]:
                    missed |= 15 ^ word(sig[v])
            common &= missed
        need = 15 ^ common
        if need.bit_count() > len(pure):
            continue
        dom = {i: 15 for i in I}
        for v, z in sig.items():
            for i in adj[v] & I:
                dom[i] &= word(z)
        if any(not v for v in dom.values()):
            continue
        fixed = [-1]*N
        def dfs(left):
            if not left:
                covered = 0
                for a, b, c in pure:
                    covered |= 15 ^ ((1 << fixed[a]) | (1 << fixed[b]) | (1 << fixed[c]))
                if need & ~covered:
                    return
                rec = (N, 8, len(I), N-len(axes), ''.join(str(fixed[i]) for i in interior),
                       *(sig[i] for i in normals), *tail)
                yield ' '.join(map(str, rec))+'\n'
                return
            score = 5
            for i in left:
                d = dom[i]
                for v in previous[i]:
                    if fixed[v] >= 0:
                        d &= ~(1 << fixed[v])
                for v in twins.get(i, ()):
                    if fixed[v] < 0:
                        continue
                    if v < i:
                        d &= ~((1 << (fixed[v]+1))-1)
                    if i < v:
                        d &= (1 << fixed[v])-1
                if d == 0:
                    return
                if d.bit_count() < score:
                    u, opts, score = i, d, d.bit_count()
            for v in range(4):
                if opts >> v & 1:
                    fixed[u] = v
                    yield from dfs(left-{u})
                    fixed[u] = -1
        yield from dfs(I)


def final_source(T):
    from seven_contacts import source
    s = source()
    s = s.replace('axis[1]>=0 && axis[2]>=0 && (axis[3]>=0 || NT<=13)', 'axis[1]>=0')
    s = s.replace('26<=N', '24<=N')
    s = s.replace('int main(){', '''vector<Edge> required;
bool force(State& root){
    for(auto [x,y]:required){
        int j=idx[x][y];
        if(j<0 || !root.ok(edges[j]) || !root.take(j))return false;
    }
    // Y is the only positive normal of plane 3. Every neighbour of
    // Y is fixed. The negative normal Z, if present, meets at most
    // two occurrences from the six remaining bases.
    int y=-1;
    for(int i=n;i<start_axes;i++)if(plane[i]==3){
        if(positive[i]){assert(y<0);y=i;}
        else{
            root.cap[i]=min<int>(root.cap[i],k0[i]+2);
            if(root.k[i]>root.cap[i])return false;
        }
    }
    assert(y>=0);
    for(int j=0;j<count_edges;j++)if(edges[j].x==y||edges[j].y==y)
        root.open.drop(j);
    return true;
}
int main(){''')
    s = s.replace('        State root;', '''        int c;cin>>c;
        required.resize(c);
        for(auto& e:required)cin>>e.x>>e.y;
        assert(cin);
        State root;''')
    s = s.replace('if(!root.init()||!root.degrees())continue;',
                  'if(!root.init()||!root.degrees()||!force(root))continue;')
    if T == 12:
        # Keep the static transversal lists, including degree obligations
        # and the bounds on the nine active contexts at the two centres.
        helpers = (HERE/'pair_active.inc').read_text()
        s = s.replace('void lower(const State& h){',
                      helpers+'\nvoid lower(const State& h){')
        s = s.replace('    lower(h);', """    lower(h);
    assert(popcount(high)==2);
    poles[0].init(countr_zero(high),h);
    poles[1].init(countr_zero(high&(high-1)),h);""")
        s = s.replace('    if(best.empty()){', """    for(auto& p:poles)if(!p.update(h,filter))return;
    if(best.empty()){""")
        assert 'poles[1].init' in s and '!p.update' in s
    else:
        lo = s.index('vector<Row> rows;')
        hi = s.index('void read_input(){', lo)
        search = (HERE/'pair_transversals.inc').read_text()
        s = s[:lo]+search+s[hi:]
        s = s.replace('        conflicts(root);prepare(root);', '')
    assert all(t in s for t in ('!force(root)', 'required.resize(c)', 'assert(axis[1]>=0)'))
    return s


def build(work, T):
    model = HERE.parent
    h = (model/'interior/log_order.hpp').read_text()
    for before, after in [('Limit<=14', 'Limit<=22'),
                          ('0x55555555', '0x5555555555555555ULL'),
                          ('0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL'),
                          ('MaxEdges=45', 'MaxEdges=80')]:
        assert h.count(before) == 1
        h = h.replace(before, after)
    (work/'log_order.hpp').write_text(h)
    (work/'check.cpp').write_text(final_source(T))
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, '-I', model, f'-DNT={T}', work/'check.cpp', '-o', work/f'check{T}'],
                   check=True)


def run(tag, work):
    p, q, dx, dy = args = tuple(map(int, tag))
    T = p+q+6
    checker = work/f'check{T}'
    lines = []
    for form in forms(*args):
        data = encode(*args, *form)
        if data:
            lines.append(data)
    print(tag, 'graphs', len(lines), flush=True)
    tails = subprocess.check_output([work/'ones'], input=''.join(lines).encode('ascii'))
    if not tails:
        return
    if not checker.exists():
        build(work, T)
    count = 0
    with tempfile.TemporaryFile() as batch:
        for j in map(int, tails.splitlines()):
            for rec in frames(lines[j-1]):
                for record in records(rec):
                    batch.write(record.encode('ascii'))
                    count += 1
        print(tag, 'frames', count, flush=True)
        batch.seek(0)
        subprocess.run([checker], stdin=batch, check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    profiles = ['5500', '5510', '5511', '5400', '5410', '5401', '5411',
                '5311', '4400', '4410', '4411', '3300', '3310', '3311']
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                        HERE/'pair_ones.cpp', '-o', work/'ones'], check=True)
        for tag in sys.argv[1:] or profiles:
            assert tag in profiles
            run(tag, work)


if __name__ == '__main__':
    main()
