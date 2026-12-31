"""Finite check for 056f. Uses 056e, adapted to the full geometric star."""
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

import seven
from six import encode, replace_once, symmetries

HERE = Path(__file__).resolve().parent


def forms():
    yield ['012', '01', '02', '03', '12', '13', '23']
    yield ['012', '013', '02', '03', '12', '13', '23']
    for extra in ('23', '01', '012', '123'):
        yield ['012', '013', '023', '23', '13', '12', extra]
    yield ['012', '013', '023', '123', '01', '02', '03']


def witness_orbits(words, vertices):
    """Choose one extra interior neighbour of each side normal."""
    if len(vertices) != 18:
        return
    sides = {int(w[0]) ^ int(w[1]): j for j, w in enumerate(words) if len(w) == 2}
    assert sorted(sides) == [1, 2, 3]
    options = []
    for i in (1, 2, 3):
        side = sides[i]
        options.append([x for x, (c, j) in enumerate(vertices)
                        if j != side and str(c) in words[side]])
    sym = []
    for pi, perm in symmetries(words):
        if pi[0] == 0:
            order = tuple(pi.index(i)-1 for i in (1, 2, 3))
            image = [vertices.index((pi[c], perm[j])) for c, j in vertices]
            sym.append((order, image))

    def least(t):
        return min(tuple(image[t[k]] for k in order) for order, image in sym)

    for t in product(*options):
        if least(t) != t:
            continue
        masks = []
        for j in range(3):
            masks.append(sum(1 << x for x in options[j]
                             if least(t[:j]+(x,)+t[j+1:]) < t))
        yield (*t, *masks)


def graph(words):
    vertices = [(int(c), j) for c in '0123' for j, w in enumerate(words) if c in w]
    edges = {(x, y) for x, (_, a) in enumerate(vertices)
             for y, (_, b) in enumerate(vertices) if x < y and a == b}
    colours = ''.join(str(c) for c, _ in vertices)
    roots = list(witness_orbits(words, vertices))
    lines = [f'{encode(len(vertices), edges)} {colours} {len(roots)}']
    for r in roots:
        lines.append(' '.join(map(str, r)))
    return '\n'.join(lines)+'\n'


def compile_star(work):
    # Reuse the prelabelled 056e reader and ordering calculations.
    seven.compile_check(work)
    order = (work/'log_order.hpp').read_text()
    order = replace_once(order, 'static_assert(Limit<=17);', 'static_assert(Limit<=18);')
    (work/'log_order.hpp').write_text(order)
    rel = (work/'relations.cpp').read_text()
    for old, new in [
        ('2<=Limit && Limit<=17', '2<=Limit && Limit<=18'),
        ('Bits = 136', 'Bits = 153'),
        # List every geometric triple. No new interior triangle or side.
        ('if((adjacent[x]&bit(y)) && (!i || i!=d))return false;',
         'if(adjacent[x]&bit(y))return false;\n        if(!possible(i,x,y,adjacent,same))return false;'),
        ('if(!d || (adjacent[x]&adjacent[y]&(p.adjacent[x]|p.adjacent[y])))return false;',
         'if(!d || (adjacent[x]&adjacent[y]) || (same[d][x]&bit(y)))return false;'),
        # Count at most one contact per pair of residual bases.
        ('struct State {', '#include "star.hpp"\nstruct State : Slots {'),
        ('            free.drop(e);', '            if(!record(owner[x],owner[y]))return false;\n            free.drop(e);'),
        ('        Mask after=less[i][x]|less[i][y];',
         '        if(!record_merge(i,group,same[i]))return false;\n        Mask after=less[i][x]|less[i][y];'),
        ('    State root;', '    star_init(*this);\n    State root;'),
        # Additional clauses, paired-group propagation and root symmetries.
        ('#include "budget.hpp"', ''),
        ('vector<Set> rows;', 'vector<Set> rows;\n#include "star_search.hpp"'),
        ('    stable_sort(rows.begin()', '    contact_rows(p,root);\n    stable_sort(rows.begin()'),
        ('    Set best;', '    Mask can[4]{};\n    reachable(p,state,can);\n    Set best;'),
        ('if(child.select(p,e) && budget(p,child))', 'if(child.select(p,e) && combine(p,child))'),
        ('budget_init(*this);search(*this,root);', 'run_representatives(*this,root);'),
        ('        p.solve();', '        read_representatives();\n        p.solve();'),
    ]:
        rel = replace_once(rel, old, new)
    assert rel.count('if(!state.allowed(p,e)){') == 2
    rel = rel.replace('if(!state.allowed(p,e)){', 'if(!possible_here(p,state,can,e)){')
    (work/'star.cpp').write_text(rel)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-DKS_INTERIORS=18', '-DKS_SIGNED_ORDERS', '-DKS_PROGRESS', '-I', HERE,
                    work/'star.cpp', '-o', work/'star'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = [graph(words) for words in forms()]
    assert [s.count('\n')-1 for s in data] == [0, 0, 0, 0, 123, 88, 96]
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_star(work)
        for i, record in enumerate(data):
            print('Form', i+1, 'witness triples', record.count('\n')-1, flush=True)
            out = subprocess.check_output([work/'star'], input=record.encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
