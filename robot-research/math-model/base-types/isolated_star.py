"""056ba. Angular pressure and the input to active_five.cpp. Standard Python 3."""
from collections import Counter
from itertools import combinations, permutations, product
import runpy
import subprocess
import sys

from blocked_candidates import ROOT, UNIT, A, data, price, pressure, savings

flat = runpy.run_path(str(ROOT / 'flat-data' / 'check.py'))
# The order of the five bases is also used in the active search.
PENTAGON = ((0,1,5),(1,2,6),(2,3,7),(3,4,8),(4,0,9))
PATH = ((0,4,5),(0,1,6),(1,2,7),(2,3,8),(3,9,10))
FORK = ((0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10))
FIVE = (PENTAGON, PATH, FORK)
DOUBLE = (20,20,20,20,22)


def codes_of(bases):
    """Ordinary codes in ray order. These occupy the first 4 or 5 labels."""
    counts = Counter(v for row in bases for v in row)
    centres = {i for i in counts if counts[i] == 2}
    assert centres == set(range(len(centres)))
    out = []
    for i in sorted(centres):
        q = sorted(len(centres.intersection(row))-1 for row in bases if i in row)
        out.append(10*q[1]+q[0])
    return tuple(out)


def layouts(n):
    for graph in flat['graphs'](9,34-n):
        h = []
        for block in graph:
            offset = len(h)
            for neighbors in block:
                h.append({offset+i for i in flat['bits'](neighbors)})
        # data() uses 12 vertices. Reassign three of the empty tags to X.
        tags,codes,odd = data(h+[set(),set(),set()])
        assert tags[:3] == ((),(),())
        yield tags[3:]+((99,),)*3,codes,odd


def feasible(n,E,b,tags,codes,odd):
    private = n-len(codes)-1
    Z = sum(c//10+c%10 for c in codes)
    pools = [range(int(c%10==0),5-c//10-c%10) for c in codes]
    for moves in product(*pools):
        M = sum(moves)+b
        d = 2*E-M
        U = pressure.U(3,0,0,b)+sum(price(c,m) for c,m in zip(codes,moves))
        R = sum(min(m,2) for c,m in zip(codes,moves) if c>=20)
        one = A*d+U-UNIT
        two = (25*145450*d+17*U-25*UNIT
               +8*(446582*M+122963*Z+80500*odd-61000*R))
        if min(one,two)<0:
            continue
        for H in range(max(0,d-2*private),d-private+1):
            delta = 2*private+H-d
            v = one-129284*H-savings(tags,0,3)[delta]
            w = two-63500*H-17*savings(tags,1,3)[delta]
            if min(v,w)>=0:
                yield H,delta,moves,w


def profiles():
    """Check all codes through the stated E thresholds, including the double star."""
    by_code = {tuple(sorted(codes_of(B))):i for i,B in enumerate(FIVE)}
    out = {}
    for n,last in ((29,26),(30,28)):
        seen = set()
        for tags,codes,odd in layouts(n):
            assert codes not in seen
            seen.add(codes)
            for b in (2,3):
                for E in range(last+1):
                    rows = list(feasible(n,E,b,tags,codes,odd))
                    if not rows:
                        continue
                    assert E == last
                    if codes == DOUBLE:
                        assert all(m[-1]==H==0 and delta<=2 for H,delta,m,_ in rows)
                        if b == 2:
                            assert max(w for _,_,_,w in rows) == 1928992 < 8*4*61000
                        else:
                            assert 12+3*b-2 > n-7-b-1
                        print(n,codes,b,len(rows),'double star')
                        continue
                    case = by_code[codes]
                    # Return to the ordinary ray labels of the displayed five bases.
                    order = sorted(range(len(codes)),key=codes_of(FIVE[case]).__getitem__)
                    block = []
                    for H,delta,moves,_ in rows:
                        degrees = [0]*len(order)
                        for j,i in enumerate(order):
                            degrees[i] = moves[j]
                        block.append((H,delta,*degrees))
                    print(n,codes,b,len(rows),'H,delta',sorted(Counter(x[:2] for x in block).items()))
                    out[case,b] = block
        assert len(seen) == (13 if n==29 else 7)
    assert len(out)==6
    return out


def symmetries(bases,count):
    """Permute ordinary labels, then private slots within each image base."""
    common = [set(range(count)).intersection(row) for row in bases]
    assert len({tuple(sorted(x)) for x in common}) == len(bases)
    private = [[i for i in row if i>=count] for row in bases]
    for perm in permutations(range(count)):
        targets = [{perm[i] for i in row} for row in common]
        if any(s not in common for s in targets):
            continue
        images = [private[common.index(s)] for s in targets]
        for slots in product(*(permutations(x) for x in images)):
            auto = list(perm)+[0]*(15-2*count)
            for before,after in zip(private,slots):
                for i,j in zip(before,after):
                    auto[i] = j
            yield auto


def cores(bases,b):
    count = len(codes_of(bases))
    high = 15-count
    g = [set() for _ in range(high+1)]
    for row in bases:
        for i,j in combinations(row,2):
            g[i].add(j)
            g[j].add(i)
    autos = list(symmetries(bases,count))

    def allowed(i,j):
        return (i not in g[j] and not g[i]&g[j] and
                not any(g[j]&g[t] for t in g[i]))

    pairs = [(i,j) for i,j in combinations(range(high),2) if allowed(i,j)]

    def extend(start=0,edges=()):
        yield edges
        for t,(i,j) in enumerate(pairs[start:],start):
            if i in g[high] or j in g[high] or not allowed(i,j):
                continue
            g[i].add(j)
            g[j].add(i)
            yield from extend(t+1,edges+((i,j),))
            g[i].remove(j)
            g[j].remove(i)

    for size in range(b+1):
        for P in combinations(range(count,high),size):
            if any(g[i]&g[j] or i in g[j] for i,j in combinations(P,2)):
                continue
            images = [tuple(sorted(a[x] for x in P)) for a in autos]
            if min(images)<P:
                continue
            keep = [a for a,image in zip(autos,images) if image==P]
            for i in P:
                g[i].add(high)
                g[high].add(i)
            for edges in extend():
                if any(tuple(sorted(tuple(sorted((a[x],a[y]))) for x,y in edges))<edges
                       for a in keep):
                    continue
                yield P,edges
            for i in P:
                g[i].remove(high)
                g[high].remove(i)


def stream(rows):
    for case,b in sorted(rows):
        block = rows[case,b]
        for P,edges in cores(FIVE[case],b):
            nums = [case,b,sum(1<<i for i in P),len(edges)]
            nums.extend(z for edge in edges for z in edge)
            nums.append(len(block))
            nums.extend(z for row in block for z in row)
            yield ' '.join(map(str,nums))+'\n'


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit('Run python3 -B isolated_star.py /tmp/active-five')
    lines = list(stream(profiles()))
    assert len(lines)==195
    print('Core inputs',len(lines),flush=True)
    subprocess.run([sys.argv[1]],input=''.join(lines),text=True,check=True)
