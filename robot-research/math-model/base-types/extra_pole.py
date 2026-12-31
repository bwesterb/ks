"""056z. Twelve bases and extra pair X-Y of multiplicities 3 and 2 at orders 29,30."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile
import os
import subprocess

from last import SIDES, TRIPLES
from high_frame import label, normal_sets
from six import INTERIOR, replace_once

HERE = Path(__file__).resolve().parent
K = 3, 2, 0


def skeletons():
    for s in product((1, 2), range(3), range(3)):
        g = 7-sum(s)
        if g < 4:
            continue
        for t in combinations_with_replacement(TRIPLES, g):
            if len(set(t)) < 4:
                continue
            for sides in product(*(combinations_with_replacement(r, a) for r, a in zip(SIDES, s))):
                words = t+sum(sides, ())
                for ns, delta in normal_sets(K, words, s):
                    hits = [(w, h) for w, h in zip(words, ns) if h is not None and h >= 0]
                    if len(hits) > len(set(hits)):
                        continue
                    if not s[1] and any(h >= 0 for w, h in zip(words, ns) if label(w) == 1):
                        continue
                    if not s[1] and sum(label(w) == 1 and h == -1 for w, h in zip(words, ns)) == 2:
                        continue
                    for paired in range(1+int(len(set(sides[2])) == 2)):
                        yield s, paired, words, ns, delta


def orbit(words, ns):
    # Quotient by axis sign changes and permutations of equal slots.
    def code(shift):
        f = [i ^ shift for i in range(4)]
        image = [''.join(sorted(str(f[int(c)]) for c in w)) for w in words]
        marked = tuple((w, 0 if ns[j] is None else (-1 if ns[j] < 0 else 1))
                       for j, w in enumerate(image))
        target = tuple(sorted(marked))
        slots = [tuple(j for j, w in enumerate(marked) if w == v)
                 for v in sorted(set(target))]
        same = [(j, l) for j, l in combinations(range(7), 2)
                if ns[j] is not None and ns[j] == ns[l] and label(words[j]) == label(words[l])]
        for parts in product(*(permutations(a) for a in slots)):
            order = sum(parts, ())
            tau = tuple(order.index(j) for j in range(7))
            sig = target, tuple(sorted(tuple(sorted((tau[a], tau[b]))) for a, b in same))
            yield sig, (f, tau)
    images = [rec for d in range(4) for rec in code(d)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def repeat(s, paired, words, ns, p):
    # link records shared rays between the seven exterior bases.
    # Start with the shared normals. spare counts available slots in
    # each unpaired projection group before its interior repetitions.
    side = tuple(label(w) for w in words)
    link = [0]*7
    repeated = {}
    pos = []
    spare = {}
    for j in range(7):
        i = side[j]
        if i and ns[j] < 0:
            k = i, ns[j]
            if k in repeated:
                a = repeated[k]
                link[j] |= 1 << a
                link[a] |= 1 << j
            repeated[k] = j
            if i < 3 or not paired:
                spare[j] = 3-s[i-1]
    for j in spare:
        if link[j]:
            continue
        if side[j] == 2 or (side[j] == 1 and not s[1]):
            spare[j] -= 1
    for j, k in combinations(range(7), 2):
        if side[j] and side[j] == side[k]:
            continue
        if spare.get(j) == 0 or spare.get(k) == 0:
            continue
        for c in words[j]:
            if c in words[k]:
                pos.append((int(c), j, k))
    used = [0]*7

    def add(rem, z, rep):
        if not rem:
            # At any axis with five untouched bases count at most
            # two repeated rays in those bases, including normals.
            for i, t in enumerate(s, 1):
                if t != 2:
                    continue
                q = sum(side[j] != i and side[k] != i for _, (j, k) in rep)
                if i == 3 and q > int(paired):
                    return
                q += sum(side[j] != i and bool(link0[j] >> j) for j in range(7))
                if q > 2:
                    return
            yield rep
            return
        for w in range(z, len(pos)-rem+1):
            c, j, k = pos[w]
            if ((used[j] | used[k]) >> c) & 1:
                continue
            # The next shared ray must create no duplicate edge,
            # triangle or square in the incidence graph on the bases.
            if (link[j] >> k) & 1 or link[j] & link[k]:
                continue
            if any(link[a] & link[k] for a in range(7) if link[j] >> a & 1):
                continue
            if any(a in spare and
                   used[a].bit_count()+sum(used[b].bit_count() for b in range(7) if link0[a] >> b & 1) >= spare[a]
                   for a in (j, k)):
                continue
            link[j] |= 1 << k
            link[k] |= 1 << j
            used[j] |= 1 << c
            used[k] |= 1 << c
            yield from add(rem-1, w+1, rep+((c, (j, k)),))
            link[j] ^= 1 << k
            link[k] ^= 1 << j
            used[j] ^= 1 << c
            used[k] ^= 1 << c

    link0 = list(link)
    yield from add(p, 0, ())


def forms():
    seen = set()
    for s, paired, words, ns, delta in skeletons():
        key, maps = orbit(words, ns)
        if (key, paired) in seen:
            continue
        seen.add((key, paired))
        for N in (29, 30):
            p = 33-N-delta
            if p < 0 or 21-sum(s)-p < 15:
                continue
            sub = set()
            for rep in repeat(s, paired, words, ns, p):
                least = min(tuple(sorted((f[i], tuple(sorted(tau[j] for j in a)))
                                         for i, a in rep)) for f, tau in maps)
                if least not in sub:
                    sub.add(least)
                    yield (N, *s, paired, p), (words, ns, rep)

def encode(s, paired, words, ns, rep):
    duplicates = {(j, i): min(a) for i, a in rep for j in a}
    occurrences = [[(int(c), duplicates.get((j, int(c)), j)) for c in w]
                   for j, w in enumerate(words)]
    allv = sorted(set(sum(occurrences, [])))
    colour = ''.join(str(c) for c, _ in allv)
    m = len(allv)
    unpaired = {}
    tail = []
    norm = [-1, 1]*3 + [-2, 2]*2
    for j, w in enumerate(words):
        b = [allv.index(a) for a in occurrences[j]]
        i = label(w)
        if i:
            pos = int(w[0]) in (0, i)
            d = i if pos else -i
            if ns[j] >= 0:
                y = m + 2*(sum(K[:i-1])+ns[j]) + pos
            else:
                y = unpaired.setdefault((i, ns[j]), m+len(norm))
                if y == m+len(norm):
                    norm.append(d)
            assert norm[y-m] == d
            b.append(y)
        tail.append(tuple(b))
    N = m + len(norm) + 2
    x, y = N-2, N-1
    wings = [(x if j < 3 else y, m+2*j, m+2*j+1) for j in range(5)]
    bs = wings+tail
    edges = {tuple(sorted(e)) for b in bs for e in combinations(b, 2)}
    edges.add((x, y))
    if paired:
        assert len(set(q for (i, h), q in unpaired.items() if i == 3)) == 2
        edges.add(tuple(sorted(q for (i, h), q in unpaired.items() if i == 3)))
    edges.update((h, x+i-1) for (i, j), h in unpaired.items() if i <= 2)
    adj = [0]*N
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    if any((adj[a] & adj[b]).bit_count() > 1 for a, b in combinations(range(N), 2)):
        return None
    if sum(bool(adj[a] & adj[b]) for a, b in edges) != 36:
        return None
    # Even kind designates an H3 perpendicular pair.
    # Kind 7 or 8 designates s2 = 0.
    kind = (6 if paired else 5) if s[1] else (8 if paired else 7)
    line = (N, kind, m, x, colour, *norm, 1, 2, *sum(bs, ()))
    return ' '.join(map(str, line))+'\n'


def instances():
    data = defaultdict(list)
    for tag, form in forms():
        N, a, b, c, paired, p = tag
        rec = encode((a, b, c), paired, *form)
        if rec is not None:
            assert rec.startswith(str(N)+' ')
            data[tag].append(rec)
    return data

def source():
    s = (HERE/'double_pole.cpp').read_text()
    s = replace_once(s, '1<=kind&&kind<=4', '5<=kind&&kind<=8')
    s = replace_once(s, 'popcount(high)==2 && r[axis[1]]==3 && r[n]==3',
                     'popcount(high)==1 && r[axis[1]]==3 && r[axis[2]]==2')
    s = replace_once(s, '            k[x]=k0[x]+need[x];', '''
            // X and Y in this comment denote axes 1 and 2.
            // If Y has no other residual contacts, deleting both
            // Y bases forces X in ten. Each surviving X neighbour
            // is private, with degree at most N-24. An unpaired
            // normal there cannot then have just the one extra X.
            if(kind>=7 && n<=x && x<start_axes && plane[x]==1){
                assert(r[x]==1);
                if(mate[x]<0)need[x]=2;
            }
            if(n<=x && x<start_axes && plane[x]==2 && mate[x]<0){
                bool allprivate=true;
                for(RaySet t=adj[x];t;t&=t-1)
                    if(r[countr_zero(t)]>1)allprivate=false;
                if(allprivate)need[x]=2;
            }
            k[x]=k0[x]+need[x];''')
    s = replace_once(s, '            avail[x]=x<start_axes?cap[x]-k[x]:0;', '''
            if(kind>=7 && n<=x && x<start_axes && plane[x]==1 &&
               2*r[x]+m0[x]>N-24)return false;
            avail[x]=x<start_axes?cap[x]-k[x]:0;''')
    i = s.index('        // In case C')
    j = s.index('        logs.fill();', i)
    s = s[:i]+'''
        // The two H3 normals may be perpendicular even though
        // their common perpendicular is absent.
        if(kind%2==0){
            int a=start_axes-2,b=start_axes-1;
            assert(plane[a]==3 && plane[b]==3 && positive[a]!=positive[b]);
            if(!ok({a,b}))return false;
            mate[a]=b;mate[b]=a;
            push({a,b});
        }
''' + s[j:]
    s = replace_once(s, 'add[x]=r[x]==1 && m[x]==1',
                     'add[x]=r[x]==1 && need[x]<=1 && m[x]==1')
    s = replace_once(s, 'struct State{', '''
RaySet carriers[3],must[3],activeextra;
Row links[3][30];
struct State{''')
    s = replace_once(s, '        logs.fill();', '''
        // Nonorthogonal v,z require t(v)>=r(z)+4-a, where a counts
        // how many of the two links through their common normal are
        // basis pairs. Apply with z axis 1 or 2.
        for(int i=1;i<=2;i++){
            int z=axis[i];
            carriers[i]=adj[z]&~added[z];
            must[i]=0;
            for(int x=0;x<N;x++){
                if(z==x || (adj[z]&rbit(x)))continue;
                RaySet v=adj[x]&~added[x];
                bool basis=v&adj[z];
                if(!(v&carriers[i])){
                    int possible=(x<n || basis) ? 1:0;
                    cap[x]=min<int>(cap[x],8-r[z]-r[x]+possible);
                    if(k[x]>cap[x])return false;
                }
                if(!basis && x<n)must[i]|=rbit(x);
            }
        }
        // Active shared choices with private alternatives only
        // need an extra edge to another active choice.
        activeextra=0;
        RaySet slots=((rbit(N)-1)&~(high|adj[axis[1]]));
        RaySet shared=0;
        for(int x=0;x<N;x++)if(r[x]>=2)shared|=rbit(x);
        for(auto B:bases)if(!(B&high)){
            RaySet d=B&slots&shared;
            if(popcount(d)==1){
                int x=countr_zero(d);
                if(!(added[x]&slots))activeextra|=d;
            }
        }
        logs.fill();''')
    s = replace_once(s, '    for(int x=0;x<N;x++)if(need[x]>h.m[x]){', '''
    for(int i=1;i<=2;i++)for(RaySet t=must[i];t;t&=t-1){
        int x=countr_zero(t);
        Row q;
        for(RaySet d=carriers[i];d;d&=d-1){
            int j=idx[x][countr_zero(d)];
            if(j>=0)q.add(j);
        }
        links[i][x]=q;
    }
    for(RaySet t=activeextra;t;t&=t-1){
        int x=countr_zero(t);
        Row q=incidence[x];
        for(RaySet d=h.adj[axis[1]];d;d&=d-1){
            int j=idx[x][countr_zero(d)];
            if(j>=0)q.drop(j);
        }
        rows.push_back(q);
    }
    for(int i=1;i<=3;i++)if(u[i]==5){
        for(RaySet t=more[i];t;t&=t-1){
            int x=countr_zero(t);
            Row q;
            for(int y=n;y<start_axes;y++)if(plane[y]==i && mate[y]>=0){
                int j=idx[x][y];
                if(j>=0)q.add(j);
            }
            rows.push_back(q);
        }
    }
    for(int x=0;x<N;x++)if(need[x]>h.m[x]){''')
    s = replace_once(s, '    if(best.empty()){', '''
    for(int i=1;i<=2;i++)for(RaySet t=must[i];t;t&=t-1){
        int x=countr_zero(t);
        if(h.k[x]+r[x]+r[axis[i]]>8 && !(h.added[x]&carriers[i]))
            if(!filter(links[i][x]&h.open))return;
    }
    if(best.empty()){''')
    return s

def build(work):
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    (work/'extra.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'extra.cpp', '-o', work/'extra'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = instances()
    count = Counter()
    for tag, lines in data.items():
        count[tag[0]] += len(lines)
    print(sorted(count.items()), flush=True)
    assert count == {29: 114855, 30: 36662}
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(work)
        for tag, lines in sorted(data.items()):
            print(tag, len(lines), flush=True)
            out = subprocess.check_output([work/'extra'], input=''.join(lines).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
