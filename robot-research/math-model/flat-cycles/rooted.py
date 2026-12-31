"""Twelve geometric bases around a specified basis. See 085e."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import ordinary_link as link
from ordinary_pair import TRIPLES, SIGNS, slots, label, replace_once

HERE = Path(__file__).resolve().parent
SIZES = {0:(35,1092698), 33:(427,42809), 41:(609,575070)}


def orbit(words, ns, loose):
    # Mark a side normal by whether it is part of an existing pair.
    # Record which slots use the same free normal.
    index = range(len(words))
    same = [(j, k) for j, k in combinations(index, 2)
            if ns[j] is not None and ns[j] == ns[k] and label(words[j]) == label(words[k])]

    def code(shift, perm):
        f = [i ^ shift for i in (0, *perm)]
        image = [''.join(sorted(str(f[int(c)]) for c in w)) for w in words]
        marked = tuple((w, 0 if ns[j] is None else (-1 if ns[j] < 0 else 1))
                       for j, w in enumerate(image))
        target = tuple(sorted(marked))
        groups = [tuple(j for j, w in enumerate(marked) if w == v)
                  for v in sorted(set(target))]
        for parts in product(*(permutations(a) for a in groups)):
            order = sum(parts, ())
            tau = tuple(order.index(j) for j in index)
            sig = target, tuple(sorted(tuple(sorted((tau[a], tau[b]))) for a, b in same))
            yield sig, (f, tau)
    perm = list(permutations((1,2,3))) if loose else [(1,2,3),(2,1,3)]
    images = [rec for d in range(4) for p in perm for rec in code(d,p)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def loose_channels():
    # Normalise the three pole octants to 1,2,3. There must be two
    # distinct normals opposite the projection sign of octant 0.
    def keep(group):
        return len(set(v for t,v in group if t == 0)) >= 2 and any(t == 1 for t,v in group)
    for s in combinations_with_replacement(range(3,6),3):
        if sum(s) <= 11:
            yield from product(*([ch for ch in slots(t,0) if keep(ch)] for t in s))


def path_channels(pattern):
    def wing(t, paired):
        for group in slots(t,1):
            if sum(v >= 0 for j,v in group) != paired:
                continue
            if len(set(group)) < t and (paired or t != 2):
                continue  # 066i
            yield group
    for a,b in product(range(1,4),repeat=2):
        if a > b and pattern == 33:
            continue
        for c in range(1,4):
            yield from product(wing(a,1),wing(b,int(pattern==33)),slots(c,0))


def skeletons(pattern):
    options = loose_channels() if not pattern else path_channels(pattern)
    for channels in options:
        s = tuple(map(len, channels))
        g = (9 if pattern else 11)-sum(s)
        if pattern:
            ss = [len(set(u)) for u in channels]
            if g < (4 if 0 in ss else 3 if ss.count(1)>=2 else 2 if 1 in ss else 0):
                continue
        delta = sum(len(group)-len(set(y for _,y in group if y < 0))
                    for group in channels)
        sides = tuple(SIGNS[i][t] for i,channel in enumerate(channels,1) for t,v in channel)
        ns = (None,)*g+tuple(v for group in channels for _,v in group)
        for interior in combinations_with_replacement(TRIPLES,g):
            if pattern and any(all(u in v for v in interior) and
                               any(all(u in SIGNS[i][t] for t, _ in group)
                                   for i, group in enumerate(channels, 1))
                               for u in '0123'):
                continue
            yield s, interior+sides, ns, delta


def emit(pattern, out):
    seen = set()
    for s,words,ns,delta in skeletons(pattern):
        key,maps = orbit(words,ns,not pattern)
        if key in seen:
            continue
        seen.add(key)
        print(*s,delta,*words,*(i or 0 for i in ns),len(maps),file=out)
        for f,t in maps:
            print(*f,*t,file=out)
    assert len(seen) == SIZES[pattern][0]


def source(pattern):
    # Use 066i on every pair of ordinary rays outside a basis.
    src = link.source('large')
    src = replace_once(src, 'k0[x] && k0[y] && ', '')
    src = replace_once(src, ' && k0[x] && k0[z]', '')
    src = replace_once(src, 'kind==11', 'kind==14' if pattern else 'kind==13')
    root = 'r[axis[1]]==2 && r[axis[2]]==2 && axis[3]<0'
    check = 'r[axis[1]]==2 && r[axis[2]]==2 && r[axis[3]]==1' if pattern else \
            'r[axis[1]]==1 && r[axis[2]]==1 && r[axis[3]]==1'
    return replace_once(src,root,check)


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pattern',type=int,choices=SIZES)
    parser.add_argument('--order',type=int,choices=(29,30),default=29)
    parser.add_argument('--emit',action='store_true',help='only output the initial forms')
    args = parser.parse_args()
    p = args.pattern
    if args.order==30 and p:
        parser.error('Only pattern 0 is checked at 30 rays')
    expected = 669545 if args.order==30 else SIZES[p][1]
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',
                        HERE/'rooted.cpp','-o',work/'rooted'],check=True)
        with (work/'words').open('w+',encoding='ascii') as f:
            emit(p,f)
            f.seek(0)
            with (work/'data').open('w+',encoding='ascii') as data:
                subprocess.run([work/'rooted',str(p),str(args.order)],stdin=f,stdout=data,check=True)
                data.seek(0)
                assert sum(1 for _ in data)==expected
                data.seek(0)
                if args.emit:
                    for line in data:
                        sys.stdout.write(line)
                else:
                    link.q.build(work,source(p))
                    subprocess.run([work/'flat'],stdin=data,check=True)


if __name__ == '__main__':
    main()
