"""An extra pair between two ordinary rays at twelve bases."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile
import os
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'base-types'))
from last import TRIPLES
from high_frame import label
from double_pole import slots, SIGNS
from six import INTERIOR, replace_once
import ordinary_frame as p

K = 2, 2, 0


def skeletons():
    for a,b in combinations_with_replacement(range(3),2):
        for c in range(3):
            s = (a,b,c)
            g = 8-sum(s)
            if g < 4 or a+b < 3:
                continue
            for channels in product(*(slots(t,k)for t,k in zip(s,K))):
                delta = sum(len(group)-len(set(y for _,y in group if y<0))
                            for group in channels)
                if delta < 2:
                    continue
                sides = tuple(SIGNS[i][t] for i,channel in enumerate(channels,1)
                              for t,v in channel)
                ns = (None,)*g+tuple(v for group in channels for _,v in group)
                for interior in combinations_with_replacement(TRIPLES,g):
                    if len(set(interior)) != 4:
                        continue
                    words = interior+sides
                    yield s, words, ns, delta


def orbit(words, ns):
    # Quotient by axis sign changes, the axis swap, and permutations of equal slots.
    def code(shift, swap):
        f = [i ^ shift for i in ((0,2,1,3) if swap else range(4))]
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
    images = [rec for d in range(4) for switch in (False,True) for rec in code(d,switch)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def encode(words, ns, rep, order=29):
    duplicates = {(j, i): min(a) for i, a in rep for j in a}
    occurrences = [[(int(c), duplicates.get((j, int(c)), j)) for c in w]
                   for j, w in enumerate(words)]
    allv = sorted(set(sum(occurrences, [])))
    colour = ''.join(str(c) for c, _ in allv)
    m = len(allv)
    unpaired = {}
    tail = []
    norm = [-1, 1]*2 + [-2, 2]*2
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
    wings = [(x if j < 2 else y, m+2*j, m+2*j+1) for j in range(4)]
    bs = wings+tail
    edges = {tuple(sorted(e)) for b in bs for e in combinations(b, 2)}
    edges.add((x, y))
    edges.update((h, x+i-1) for (i, j), h in unpaired.items() if i <= 2)
    adj = [0]*N
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    if any((adj[a] & adj[b]).bit_count() > 1 for a, b in combinations(range(N), 2)):
        return None
    if sum(bool(adj[a] & adj[b]) for a, b in edges) != 36:
        return None
    assert N == order
    kind = 11
    line = (N, kind, m, x, colour, *norm, 1, 2, *sum(bs, ()))
    return ' '.join(map(str, line))+'\n'


def forms():
    seen = set()
    for s, words, ns, delta in skeletons():
        h = tuple(sum(label(w)==i and ns[j]>=0 for j,w in enumerate(words))
                  for i in [1,2])
        if not min(h) or sum(h) != delta:
            continue
        key, maps = orbit(words, ns)
        if key in seen:
            continue
        seen.add(key)
        n = 5-delta
        sub = set()
        for rep in p.repeat(s, words, ns, n):
            least = min(tuple(sorted((f[i],tuple(sorted(tau[j] for j in a)))
                                     for i,a in rep)) for f,tau in maps)
            if least in sub:
                continue
            sub.add(least)
            yield (*s,n), (words,ns,rep)


def instances():
    data = defaultdict(list)
    for tag, form in forms():
        rec = encode(*form)
        if rec is not None:
            data[tag].append(rec)
    return data


def source():
    s = p.source()
    s = replace_once(s, 'kind==10', 'kind==11')
    s = replace_once(s, 'r[axis[3]]==2', 'axis[3]<0')
    return s



def build(work, code=None):
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    (work/'flat.cpp').write_text(source() if code is None else code)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'flat.cpp', '-o', work/'flat'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = instances()
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(work)
        for tag, lines in sorted(data.items()):
            print(tag, len(lines), flush=True)
        stream = ''.join(line for tag in sorted(data) for line in data[tag])
        out = subprocess.check_output([work/'flat'], input=stream.encode('ascii'))
        if out:
            print(out[:2000].decode('ascii'))
            raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
