"""Finite check for 056. Uses the signed order code of 047d and the
linear equality calculation of 047c, adapted in a temporary directory.
"""
from collections import Counter
from itertools import combinations, permutations, product
import os
from pathlib import Path
import subprocess
import tempfile

import profiles

INTERIOR = Path(__file__).resolve().parents[1]/'interior'


def partitions(occurrences):
    """All partitions into nonempty classes of identified occurrences."""
    if not occurrences:
        yield ()
        return
    x, *rest = occurrences
    for blocks in partitions(rest):
        yield ((x,),) + blocks
        for i, block in enumerate(blocks):
            yield blocks[:i] + ((x,) + block,) + blocks[i+1:]


def encode(n, edges):
    bits = ''.join('1' if (j, i) in edges else '0' for i in range(n) for j in range(i))
    return chr(n+63) + ''.join(chr(63+int(bits[k:k+6].ljust(6, '0'), 2))
                              for k in range(0, len(bits), 6))


def symmetries(contexts):
    for pi in permutations(range(4)):
        renamed = [''.join(sorted(str(pi[int(c)]) for c in t)) for t in contexts]
        if sorted(renamed) == sorted(contexts):
            for perm in permutations(range(len(contexts))):
                if all(t == contexts[perm[j]] for j, t in enumerate(renamed)):
                    yield pi, perm


def graphs(extra):
    """One generator per multiset of octant words."""
    contexts = ['012', '013', '023', '123'] + ([extra] if extra else [])
    yield from incidences(contexts)


def incidences(contexts, minimum=0, maximum=None):
    side = {j: int(t[0]) ^ int(t[1]) for j, t in enumerate(contexts) if len(t) == 2}
    at = [[j for j, t in enumerate(contexts) if str(c) in t] for c in range(4)]
    sym = list(symmetries(contexts))
    seen = set()
    for blocks in product(*(partitions(q) for q in at)):
        vertices = [(c, t) for c, part in enumerate(blocks) for t in part]
        n = len(vertices)
        if n < minimum or (maximum is not None and n > maximum):
            continue
        # A given interior has at most one neighbour in a coordinate
        # plane, hence occurs at most once in a side edge of each label.
        if any(len({side[j] for j in t if j in side}) < sum(j in side for j in t)
               for _, t in vertices if len(t) > 1):
            continue
        bases = [{i for i, (_, t) in enumerate(vertices) if j in t}
                 for j in range(len(contexts))]
        if any(len(x & y) > 1 for x, y in combinations(bases, 2)):
            continue
        edges = {tuple(sorted(e)) for q in bases for e in combinations(q, 2)}
        neigh = [{v for u, v in edges if u == x} | {u for u, v in edges if v == x}
                 for x in range(n)]
        if any(len(x & y) > 1 for x, y in combinations(neigh, 2)):
            continue
        if sum(1 for x, y in edges if neigh[x] & neigh[y]) != sum(
                3 for q in bases if len(q) == 3):
            continue
        key = min(tuple(sorted((pi[c], tuple(sorted(perm[i] for i in t)))
                               for c, t in vertices)) for pi, perm in sym)
        if key in seen:
            continue
        seen.add(key)
        yield encode(n, edges), ''.join(str(c) for c, _ in vertices)


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def compile_check(work):
    # There are at most 30 signed variables per coordinate, in a 32-bit mask.
    order = (INTERIOR/'log_order.hpp').read_text()
    order = replace_once(order, 'static_assert(Limit<=14);', 'static_assert(Limit<=15);')
    (work/'log_order.hpp').write_text(order)

    # Read preassigned colours, bypassing the symmetry reductions in 047d.
    rel = (INTERIOR/'relations.cpp').read_text()
    rel = replace_once(rel, 'if(p.read(s))p.assign(0,-1);', '''if(p.read(s)){
            string colours;
            cin>>colours;
            assert(colours.size()==n);
            for(int i=0;i<n;++i)p.colour[i]=colours[i]-'0';
            assert(p.label());
            p.solve();
        }''')
    rel = replace_once(rel, 'if(!first())return;', '')
    rel = replace_once(rel, 'if(automorphisms.size()==4096 && !unique())return;', '')

    # A geometric triple may be unlisted. Its third ray may be in a plane,
    # even with the two interior endpoints already adjacent. We also allow
    # triangles made entirely of extra interior edges.
    rel = replace_once(rel, 'if(adjacent[x]&bit(y))return false;',
                       'if((adjacent[x]&bit(y)) && (!i || i!=d))return false;')
    rel = replace_once(rel,
                       'if(!d || (adjacent[x]&adjacent[y]) || (same[d][x]&bit(y)))return false;',
                       'if(!d || (adjacent[x]&adjacent[y]&(p.adjacent[x]|p.adjacent[y])))return false;')
    (work/'relations.cpp').write_text(rel)

    # Use only the first (forcing a strict term to zero) test of 047c.
    log = (INTERIOR/'logs13.cpp').read_text()
    for old, new in [
        ('constexpr int n = 13, N = 2*n;', 'int n; constexpr int N = 30;'),
        ('s.size()<=24', 's.size()<=32'),
        ('value>>78', 'value>>105'),
        ('int col[n];', 'int col[15];'),
        ('assert(cin && name.size()==14 && name[0]==63+n && octants.size()==n);',
         'n=name[0]-63;assert(cin && 2<=n && n<=15 && octants.size()==n);'),
        ('if(impossible(f))return 2;', 'return 0;')
    ]:
        log = replace_once(log, old, new)
    (work/'logs.cpp').write_text(log)

    for name in ('relations', 'logs'):
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-DKS_INTERIORS=15', '-DKS_SIGNED_ORDERS',
                        work/(name+'.cpp'), '-o', work/name], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = []
    for extra, expected in [('', 10), ('01', 284), ('012', 196)]:
        cases = sorted(graphs(extra))
        assert len(cases) == expected
        print('Extra', extra or 'none', 'graphs', len(cases),
              'by order', dict(sorted(Counter(len(c) for _, c in cases).items())), flush=True)
        data.extend(f'{g} {c}\n' for g, c in cases)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        records = subprocess.check_output([work/'relations'], input=''.join(data).encode('ascii'))
        assert records.count(b'\n') == 63011
        assert not subprocess.check_output([work/'logs'], input=records)
    profiles.check('peres33')
    print('All checks passed')


if __name__ == '__main__':
    main()
