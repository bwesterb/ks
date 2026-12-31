"""Projection search at a frame (X,Y,Z) of multiplicities (2,2,2)."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile
import os
import subprocess
import sys

from row_priority import order_rows

from last import TRIPLES
from high_frame import label
from double_pole import slots, SIGNS
from six import INTERIOR, replace_once

K = 1, 1, 1


def axes_ok(s, channels):
    for i in range(3):
        w = [sum(t == sign for t, _ in channels[j % 3])
             for sign in range(2) for j in (i+1, i+2)]
        if sum(abs(a-b) for a, b in zip(w, w[1:]+w[:1])) > 2*(4-s[i]):
            return False
    return True


def skeletons():
    for s in combinations_with_replacement(range(3), 3):
        g = 8-sum(s)
        for channels in product(*(slots(a, k) for a, k in zip(s, K))):
            ss = [len(set(u)) for u in channels]
            if g < (4 if 0 in ss else 3 if ss.count(1) >= 2 else 2 if 1 in ss else 0):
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
    # Quotient by signed axis permutations and basis permutations.
    def code(shift, perm):
        f = [i ^ shift for i in (0, *perm)]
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
    images = [rec for d in range(4) for perm in permutations((1,2,3)) for rec in code(d,perm)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def repeat(s, words, ns, p):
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


def forms(p0, orders):
    seen = set()
    for s, words, ns, delta in skeletons():
        key, maps = orbit(words, ns)
        if key in seen:
            continue
        seen.add(key)
        for N in orders:
            p = 33-N-delta
            if p != p0 or 24-sum(s)-p < 15:
                continue
            sub = set()
            for rep in repeat(s, words, ns, p):
                least = min(tuple(sorted((f[i], tuple(sorted(tau[j] for j in a)))
                                         for i, a in rep)) for f, tau in maps)
                if least not in sub:
                    sub.add(least)
                    yield (N, *s, p), (words, ns, rep)


def encode(words, ns, rep):
    duplicates = {(j, i): min(a) for i, a in rep for j in a}
    occurrences = [[(int(c), duplicates.get((j, int(c)), j)) for c in w]
                   for j, w in enumerate(words)]
    allv = sorted(set(sum(occurrences, [])))
    colour = ''.join(str(c) for c, _ in allv)
    m = len(allv)
    unpaired = {}
    tail = []
    norm = [-1, 1, -2, 2, -3, 3]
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
    wings = [(x+j, m+2*j, m+2*j+1) for j in range(3)]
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
    kind = 10
    line = (N, kind, m, x, colour, *norm, 1, 2, 3, *sum(bs, ()))
    return ' '.join(map(str, line))+'\n'


def instances(p, orders):
    data = defaultdict(list)
    for tag, form in forms(p, orders):
        rec = encode(*form)
        if rec is not None:
            data[tag].append(rec)
    return data


HERE = Path(__file__).resolve().parent

def source():
    s = (HERE/'double_pole.cpp').read_text()
    s = replace_once(s, '1<=kind&&kind<=4', 'kind==10')
    s = replace_once(s, 'popcount(high)==2 && r[axis[1]]==3 && r[n]==3',
                     '!high && r[axis[1]]==2 && r[axis[2]]==2 && r[axis[3]]==2')
    s = replace_once(s, 'cap[x]=7-r[x];', 'cap[x]=6-r[x];')
    s = replace_once(s, '29<=N&&N<=30', '25<=N&&N<=30')
    s = order_rows(s)
    s = replace_once(s, 'void solve(State h', """
// Store, for each edge, the rows containing it.
using Wide=Mask __attribute__((vector_size(64)));
vector<Wide> contains[MAXE],live[MAXE+2];
int groups;
void index_rows(){
    groups=(rows.size()+511)/512;
    live[0].assign(groups,Wide{});
    for(int e=0;e<count_edges;e++)contains[e].assign(groups,Wide{});
    int j=0;
    for(auto q:rows){
        int g=j/512, w=j/64%8, t=j%64;
        live[0][g][w]|=bit(t);
        while(!q.empty()){int e=q.take();contains[e][g][w]|=bit(t);}
        ++j;
    }
}
void solve(State h""")
    i = s.index('    for(int v:active_rows[depth])')
    j = s.index('    if(best.empty())', i)
    s = s[:i]+"""
    auto &here=live[depth],&later=live[depth+1];
    later.resize(groups);
    int pool_id[MAXE],pool_n=0;
    for(Row q=h.open;!q.empty();)pool_id[pool_n++]=q.take();
    for(int j=0;j<groups;j++){
        Wide l=here[j];
        if(incoming>=0)l&=~contains[incoming][j];
        later[j]=l;
        Wide a{},b{},c{},d{};
        for(int i=0;i<pool_n;i++){
            Wide q=contains[pool_id[i]][j];
            d|=q&c;c|=q&b;b|=q&a;a|=q;
        }
        Wide bad=l&~a;
        Mask fail=0;
        for(int w=0;w<8;w++)fail|=bad[w];
        if(fail)return;
        Wide shortrow=l&~d;
        for(int w=0;w<8;w++)for(Mask m=shortrow[w];m;m&=m-1){
            auto& row=rows[512*j+64*w+countr_zero(m)];
            if(!filter(row&h.open))return;
        }
    }
    if(minimum>3)for(int j=0;j<groups;j++){
        auto &l=later[j];
        for(int w=0;w<8;w++)for(Mask m=l[w];m;m&=m-1){
            auto& row=rows[512*j+64*w+countr_zero(m)];
            if(!filter(row&h.open))return;
        }
    }
""" + s[j:]
    s = replace_once(s, 'conflicts(root);prepare(root);',
                     'conflicts(root);prepare(root);index_rows();')
    return s


def build(work):
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    (work/'flat.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'flat.cpp', '-o', work/'flat'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    p = int(sys.argv[1])
    orders = (int(sys.argv[2]),) if len(sys.argv) > 2 else (29, 30)
    assert p in (0, 1, 2)
    assert all(25 <= n <= 30 for n in orders)
    data = instances(p, orders)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(work)
        for tag, lines in sorted(data.items()):
            print(tag, len(lines), flush=True)
            out = subprocess.check_output([work/'flat'], input=''.join(lines).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
