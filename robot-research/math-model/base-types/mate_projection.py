"""Projection search at a frame (X,Y,Z) of multiplicities (3,2,1)."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile
import os
import subprocess

from last import TRIPLES
from high_frame import label
from double_pole import slots, SIGNS
from six import INTERIOR, replace_once

K = 2, 1, 0


def axes_ok(s, channels):
    for i in range(3):
        w = [sum(t == sign for t, _ in channels[j % 3])
             for sign in range(2) for j in (i+1, i+2)]
        if sum(abs(a-b) for a, b in zip(w, w[1:]+w[:1])) > 2*(4-s[i]):
            return False
    return True


def skeletons(h):
    for s in product((1, 2, 3), repeat=3):
        g = 8-sum(s)
        if g < 0 or s[0] < h-1:
            continue
        for channels in product(*(slots(a, k) for a, k in zip(s, K))):
            first = channels[0]
            if sum(v >= 0 for t, v in first) != h-1:
                continue
            if len(set(v for t, v in first)) != s[0]:
                continue
            ss = [len(set(u)) for u in channels]
            if g < (3 if ss.count(1)>=2 else 2 if ss.count(1) else 0):
                continue
            if not axes_ok(s, channels):
                continue
            sides = tuple(SIGNS[i][t] for i, g0 in enumerate(channels, 1) for t, v in g0)
            ns = (None,)*g + tuple(v for group in channels for _, v in group)
            delta = sum(len(group)-len(set(y for _, y in group if y < 0))
                        for group in channels)
            for interior in combinations_with_replacement(TRIPLES, g):
                if any(all(u in v for v in interior) and
                       any(all(u in SIGNS[i][t] for t, _ in group)
                           for i, group in enumerate(channels, 1))
                       for u in '0123'):
                    continue
                yield s, interior+sides, ns, delta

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
        same = [(j, l) for j, l in combinations(range(8), 2)
                if ns[j] is not None and ns[j] == ns[l] and label(words[j]) == label(words[l])]
        for parts in product(*(permutations(a) for a in slots)):
            order = sum(parts, ())
            tau = tuple(order.index(j) for j in range(8))
            sig = target, tuple(sorted(tuple(sorted((tau[a], tau[b]))) for a, b in same))
            yield sig, (f, tau)
    images = [rec for d in range(4) for rec in code(d)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def repeat(s, words, ns, p, support=False):
    h = 1+sum(label(w)==1 and t>=0 for w,t in zip(words,ns))
    side = tuple(label(w) for w in words)
    link = [0]*8
    repeated = {}
    pos = []
    spare = {}
    for j in range(8):
        i = side[j]
        if i and ns[j] < 0:
            k = i, ns[j]
            if k in repeated:
                a = repeated[k]
                link[j] |= 1 << a
                link[a] |= 1 << j
            repeated[k] = j
            spare[j] = 4-s[i-1]
    for j in list(spare):
        if link[j]:
            continue
        if side[j] != 1:
            spare[j] -= 1
    for j, k in combinations(range(8), 2):
        if side[j] and side[j] == side[k]:
            continue
        if spare.get(j) == 0 or spare.get(k) == 0:
            continue
        for c in words[j]:
            if c in words[k]:
                pos.append((int(c), j, k))
    used = [0]*8

    def add(rem, z, rep):
        if not rem:
            for i, t in enumerate(s, 1):
                if t != 3:
                    continue
                q = sum(side[j] != i and side[k] != i for _, (j, k) in rep)
                if not support and i == 1 and sum(s)<8 and q>3-h:
                    return
                if q > K[i-1]:
                    return
                q += sum(side[j] != i and bool(link0[j] >> j) for j in range(8))
                if q > 2:
                    return
            if s[0] == 3:
                # A shared interior in an unpaired H1 side requires a
                # cubic source at X. At most one is allowed by 058.
                if sum(used[j].bit_count() for j in range(8)
                       if side[j] == 1 and ns[j] < 0) > 1:
                    return
            yield rep
            return
        for w in range(z, len(pos)-rem+1):
            c, j, k = pos[w]
            if ((used[j] | used[k]) >> c) & 1:
                continue
            if (link[j] >> k)&1 or link[j] & link[k]:
                continue
            if any(link[a] & link[k] for a in range(8) if link[j] >> a & 1):
                continue
            if any(a in spare and
                   used[a].bit_count()+sum(used[b].bit_count() for b in range(8) if link0[a] >> b & 1) >= spare[a]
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


def forms(h, orders=(29, 30), support=False):
    seen = set()
    for s, words, ns, delta in skeletons(h):
        key, maps = orbit(words, ns)
        if key in seen:
            continue
        seen.add(key)
        for N in orders:
            p = 33-N-delta
            if p < 0 or 24-sum(s)-p < 15:
                continue
            sub = set()
            for rep in repeat(s, words, ns, p, support):
                least = min(tuple(sorted((f[i], tuple(sorted(tau[j] for j in a)))
                                         for i, a in rep)) for f, tau in maps)
                if least not in sub:
                    sub.add(least)
                    yield (N, *s, h, p), (words, ns, rep)

def encode(s, h, words, ns, rep, support=False):
    duplicates = {(j, i): min(a) for i, a in rep for j in a}
    occurrences = [[(int(c), duplicates.get((j, int(c)), j)) for c in w]
                   for j, w in enumerate(words)]
    allv = sorted(set(sum(occurrences, [])))
    colour = ''.join(str(c) for c, _ in allv)
    m = len(allv)
    unpaired = {}
    tail = []
    norm = [-1, 1]*2 + [-2, 2]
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
    N = m + len(norm) + 3
    x, y, z = N-3, N-2, N-1
    wings = [(x if j < 2 else y, m+2*j, m+2*j+1) for j in range(3)]
    bs = [(x,y,z)]+wings+tail
    edges = {tuple(sorted(e)) for b in bs for e in combinations(b, 2)}
    edges.update((u, x+i-1) for (i, j), u in unpaired.items())
    adj = [0]*N
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    if any((adj[a] & adj[b]).bit_count() > 1 for a, b in combinations(range(N), 2)):
        return None
    if sum(bool(adj[a] & adj[b]) for a, b in edges) != 36:
        return None
    # X is the canonical anchor. Choose the largest sum on the
    # other two axes among X bases with one ordinary mate.
    r = Counter(sum(bs, ()))
    # Optionally prioritise the number of active ordinary
    # rays touching these axes, breaking ties by the same sum.
    anchor = sum(r[u] == 2 and not (adj[x] >> u & 1)
                 and bool((adj[y] | adj[z]) >> u & 1)
                 for u in range(x))
    for _, v, w in wings[:2]:
        if r[v] == r[w] == 1: continue
        if r[w] == 2: v, w = w, v
        assert r[v] == 2 and r[w] == 1
        shared = sum(r[u] == 2 for B in tail if v in B for u in B if u != v)
        if support and shared != anchor:
            if shared > anchor:
                return None
            continue
        if max(1, shared) + 1 > s[1]+s[2]:
            return None
    kind = 8+h
    line = (N, kind, m, x, colour, *norm, 1, 2, 3, *sum(bs, ()))
    return ' '.join(map(str, line))+'\n'


def instances(h, orders=(29, 30), support=False):
    data = defaultdict(list)
    for tag, form in forms(h, orders, support):
        N, a, b, c, h, p = tag
        rec = encode((a,b,c), h, *form, support=support)
        if rec is not None:
            data[tag].append(rec)
    return data
def source():
    from extra_pole import source as initial
    s = initial()
    s = replace_once(s, '5<=kind&&kind<=8', '9<=kind&&kind<=11')
    i = s.index('            // If Y has no')
    j = s.index('            k[x]=k0[x]+need[x];', i)
    s = s[:i]+"""
            // Private active normals already require an extra
            // neighbour besides the inactive second or third axis.
            if(n<=x && x<start_axes && plane[x]!=1 && mate[x]<0 && r[x]==1)
                need[x]=2;
""" + s[j:]
    i = s.index('            if(kind>=7')
    j = s.index('            avail[x]', i)
    s = s[:i]+s[j:]
    i = s.index('        // The two H3 normals')
    j = s.index('        // Nonorthogonal', i)
    s = s[:i]+s[j:]
    s = s.replace('i<=2;i++', 'i<=3;i++')
    s = replace_once(s, 'RaySet carriers[3],must[3],activeextra;\nRow links[3][30];', """
RaySet carriers[4],must[4],activeextra;
Row links[4][30];
RaySet pairs[4];
int partner[30],npairs;
""")
    s = replace_once(s, '(x<n || basis) ? 1:0;', '(x<n || basis || (added[x]&carriers[i])) ? 1:0;')
    s = replace_once(s, '        activeextra=0;', '        activeextra=0;npairs=0;')
    s = replace_once(s, '            RaySet d=B&slots&shared;', """
            if(popcount(B&slots)==2){
                assert(npairs<4);
                pairs[npairs++]=B&slots;
            }
            RaySet d=B&slots&shared;""")
    s = replace_once(s, '        logs.fill();', """
        for(RaySet t=slots;t;t&=t-1){
            int x=countr_zero(t);
            partner[x]=r[x]==1 ? 0:popcount(adj[x]&~added[x]&shared&slots);
            if(r[x]==1 && !(added[x]&slots))activeextra|=rbit(x);
        }
        logs.fill();""")
    s = replace_once(s, '        for(const auto& B:context){', """
        // Choose a (3,2,1) wing with maximal k sum.
        for(int i=n;i<n+4;i+=2)
            if(r[i]+r[i+1]==3 && k[i]+k[i+1]>k[axis[2]]+k[axis[3]])return false;
        for(const auto& B:context){""")
    s = replace_once(s, '    for(int x=0;x<N;x++)if(need[x]>h.m[x]){', """
    // Two incoming cubic sources outside the X wings would
    // force X to one in ten bases despite its ordinary mate.
    for(int i=n;i<start_axes;i++)if(plane[i]==1 && mate[i]<0)
        for(int j=n;j<i;j++)if(plane[j]==1 && mate[j]<0){
            Row q=incidence[i];
            q.unite(incidence[j]);
            rows.push_back(q);
        }
    for(int x=0;x<N;x++)if(need[x]>h.m[x]){""")
    s = replace_once(s, '    if(best.empty()){', """
    // In all but at most one pair context, each endpoint
    // has at least two active contacts (056ab).
    int low=-1;
    for(int i=0;i<npairs;i++)for(RaySet t=pairs[i];t;t&=t-1){
        int x=countr_zero(t);
        int d=h.m[x]+partner[x];
        if(d>=2)continue;
        if(d+(incidence[x]&h.open).size()>=2 &&
           d+h.cap[x]-h.k[x]+max<int>(0,need[x]-h.m[x])>=2)continue;
        if(low>=0 && low!=i)return;
        low=i;
    }
    if(low>=0)for(int i=0;i<npairs;i++)if(i!=low)
        for(RaySet t=pairs[i];t;t&=t-1){
            int x=countr_zero(t);
            if(h.m[x]+partner[x]<2 && !filter(incidence[x]&h.open))return;
        }
    if(best.empty()){""")
    return s

def build(work):
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    (work/'mate.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'mate.cpp', '-o', work/'mate'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = instances(3)
    count = Counter()
    for tag, lines in data.items():
        count[tag[0]] += len(lines)
    print(sorted(count.items()), flush=True)
    assert count == {29: 10384, 30: 983}
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(work)
        for tag, lines in sorted(data.items()):
            print(tag, len(lines), flush=True)
            out = subprocess.check_output([work/'mate'], input=''.join(lines).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
