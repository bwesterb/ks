"""Five pair contexts in two groups with no cross-contact."""
from itertools import combinations, permutations, product
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ALL = (1 << 81) - 1
USE = [0] * 12
for pos in range(81):
    for j in range(4):
        USE[3*j + pos // (3**j) % 3] |= 1 << pos


def live(rows):
    # rows[p] is the set of occupied full slots that hit binary endpoint p.
    v = [0] * 10
    for p,s in enumerate(rows):
        for i in s:
            v[p] |= USE[i]
    survive = ALL
    for i in range(0,10,2):
        survive &= ~(v[i] & v[i+1])
    return survive


def three_complete():
    # Three rows complete, fourth incomplete. The weighted metric makes
    # the forced rows and all line operations rational.
    from math import gcd

    def trial(d):
        def dot(u,v):
            return sum(a*b*c for a,b,c in zip(u,v,d))

        def reduce(v):
            l = gcd(*v)
            if not l:
                return zero
            if next(t for t in v if t)<0:
                l = -l
            return tuple(t//l for t in v)

        def perp(u,v):
            return tuple((u[i-2]*v[i-1]-u[i-1]*v[i-2])*(6//d[i])
                         for i in range(3))

        def normal(u,v):
            return reduce(perp(u,v))

        def rotate(v):
            return reduce(tuple(dot(c,v)+t for t in perp(c,v)))

        zero = (0,0,0)
        c = (1,1,1)
        full = [[(1,0,0),(0,1,0),(0,0,1)]]
        for j in range(2):
            full.append([rotate(v) for v in full[j]])
        leaves = [normal(c,v) for row in full[:2] for v in row]
        used = {c,zero,*leaves,*sum(full,[])}
        assert len(used)==17
        for row in full:
            assert all(dot(u,v)==0 for u,v in combinations(row,2))

        def inspect(u,v,w):
            slots = (u,v,w)
            if any(t in used for t in slots):
                return
            if any(dot(w,l)==0 for l in leaves):
                return
            # Every previous row needs a perpendicular pair to this one.
            assert any(all(dot(t,z) for t,z in product(row,slots)) for row in full)

        count = 0
        for e,f in permutations(leaves,2):
            if dot(e,f)==0:
                continue
            for z in sum(full,[]):
                u = normal(z,e)
                v = normal(u,f)
                inspect(u,v,normal(u,v))
                count += 1
            for p,q in product(*full[:2]):
                w = normal(p,q)
                u = normal(e,w)
                v = normal(u,w)
                if dot(v,f)==0:
                    inspect(u,v,w)
                count += 1
        return count
    tested = trial((3,2,1))+trial((2,3,1))
    print("three complete",tested,flush=True)
    assert tested==864


def legal(g,i,j):
    s = g[i]
    while s:
        x = s & -s
        if g[x.bit_length()-1] & g[j]:
            return False
        s ^= x
    return True


def put(g,i,j):
    g[i] |= 1 << j
    g[j] |= 1 << i


def graph(rows):
    g = [0] * 25
    for i in range(4):
        for a,b in combinations(range(3*i,3*i+3),2):
            put(g,a,b)
    for i in range(12,22,2):
        for a,b in combinations((i,i+1,22+int(i>=18)),2):
            put(g,a,b)
    put(g,22,24)
    put(g,23,24)
    for p,s in enumerate(rows):
        for i in s:
            if not legal(g,i,12+p):
                return
            put(g,i,12+p)
    return g


def three():
    tested = retained = 0
    # At B one pair has four hits. The other has at least three
    # unless the first is good, in which case it hits 2+2.
    for slots in product(range(3),repeat=4):
        for mask in range(1,15,2):
            rows = [[] for _ in range(10)]
            for j in range(4):
                for i in range(3):
                    rows[2*i+j%2].append(3*j+i)
                rows[6+int(not mask>>j&1)].append(3*j+slots[j])
            opts = [[(-1,0)]+[(s,t) for s in range(3) if s!=i
                                for t in (0,1)] for i in slots]
            for perm in product(*opts):
                signs = [t for s,t in perm if s>=0]
                if not signs or signs[0] or 1 not in signs:
                    continue
                if len(signs)<3 and len(rows[6])!=2:
                    continue
                rows[8],rows[9] = [],[]
                for j,(s,t) in enumerate(perm):
                    if s>=0:
                        rows[8+t].append(3*j+s)
                if any(set(rows[h]) <= set(rows[k]) for h in range(6)
                       for k in range(6,10)):
                    continue
                tested += 1
                choices = live(rows)
                assert choices
                g=graph(rows)
                if g is None:
                    continue
                for i,l in product(range(-1,3),repeat=2):
                    edges = []
                    if i>=0:
                        edges += [(3*j+i,3*((j+1)%4)+(i+1)%3) for j in range(4)]
                    if l>=0:
                        edges += [(3*j+l,3*(j+2)+l) for j in range(2)]
                    blocked = 0
                    for a,b in edges:
                        blocked |= USE[a]&USE[b]
                    if choices & ~blocked:
                        continue
                    h = g[:]
                    for a,b in edges:
                        if not legal(h,a,b):
                            break
                        put(h,a,b)
                    else:
                        retained += 1
                        yield h
    print('three',tested,retained,flush=True)
    assert (tested,retained) == (75348,5118)


def bits(s):
    while s:
        a = s & -s
        yield a.bit_length()-1
        s ^= a


def possible(r,s,u,v):
    gap = (s-r)%4
    if gap == 3:
        u,v = v,u
    return u==v==2 or (u==v if gap==2 else (u+1)%3==v)


def search(g,free,choices):
    if not choices:
        yield g
        return
    opt = None
    for p in bits(choices):
        a = [(i,j) for (i,j),m in free.items() if m & (1<<p)]
        if not a:
            return
        if opt is None or len(a)<len(opt):
            opt = a
    for i,j in opt:
        hit = free.pop((i,j))
        h = g[:]
        put(h,i,j)
        left = {e:m for e,m in free.items() if legal(h,*e)}
        yield from search(h,left,choices & ~hit)


def two():
    tested = retained = 0
    # B order is 0,1,2,3. Align the first A direction with row zero.
    perms = list(permutations(range(3)))
    for p in permutations((1,2,3)):
        order = (0,)+p
        for mask in range(15):
            where = {order[j]%2 for j in bits(mask)}
            if len(where)<2:
                continue
            for pos in product(perms,repeat=4):
                rows = [[] for _ in range(10)]
                ok = True
                for j in range(4):
                    for i in range(3):
                        slot = 3*j+i
                        a = pos[j][i]
                        if a!=2 or mask>>j&1:
                            par = 2*a+order[j]%2
                            if j>=2 and i<2 and slot-6 in rows[par]:
                                ok = False
                            rows[par].append(slot)
                        if i<2:
                            rows[6+2*i+j%2].append(slot)
                if not ok:
                    continue
                tested += 1
                choices = live(rows)
                g = graph(rows)
                if g is None:
                    continue
                free = {}
                for r,s in combinations(range(4),2):
                    for i,j in product(range(3),repeat=2):
                        if not possible(r,s,i,j):
                            continue
                        if not possible(order[r],order[s],pos[r][i],pos[s][j]):
                            continue
                        a,b = 3*r+i,3*s+j
                        if legal(g,a,b):
                            free[a,b] = USE[a]&USE[b]
                for h in search(g,free,choices):
                    retained += 1
                    yield h
    print('two',tested,retained,flush=True)
    assert (tested,retained) == (48512,18954)


def run():
    three_complete()
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'check'
        # Use a private copy to add equal-height constraints on complete
        # rows. The caller sets eq to pairs of variable indices.
        hdr = (HERE.parent/'squared_intervals.hpp').read_text()
        a = 'class Test {'
        b = 'for (auto [i,j,k] : sums) {'
        assert hdr.count(a)==hdr.count(b)==1
        hdr = hdr.replace(a, 'std::vector<std::array<int,2>> eq;\n'+a)
        hdr = hdr.replace(b, """
            for (auto [i,j] : eq) {
                if (!b[i].meet(b[j].lo, b[j].hi)) return false;
                b[j] = b[i];
            }
            """+b)
        (Path(work)/'separated_intervals.hpp').write_text(hdr)
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++17','-I',work,HERE/'separated.cpp','-o',exe],check=True)
        for part in (three,two):
            data=''.join(' '.join(map(str,g))+'\n' for g in part())
            proc=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE,check=True)
            print(proc.stdout,end='',flush=True)
            count = 5118 if part == three else 18954
            assert proc.stdout == f"tests {count} unresolved 0\n"


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
