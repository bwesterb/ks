"""Finite check for 056l, one centre pair and one isolated centre."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import thirty
from last import TRIPLES, SIDES
from six import encode, replace_once

HERE = Path(__file__).resolve().parent

# Rows indexed first by q and then by m.
ENDPOINT = ((197149, 313630, 409810, 413690),
            (None, 327305, 432935))
ISOLATED = ((15750, 172630, 316260, 360510, 384520),
            (None, 178305, 319935, 385065))


def octants(t):
    """Minimum g from the sign test of 056 section 3."""
    if min(t) == 0:
        return 4
    if sorted(t)[1] == 1:
        return 3
    return 2 if min(t) == 1 else 0


def profiles():
    """Group by mode, g, side counts, labels of the two bases of y."""
    result = defaultdict(list)
    for E, mode in product(range(35, 39), (0, 1, 3)):
        cc = int(mode == 1)
        for a, b, y, c in product(range(1, 4), range(1, 4), range(1, 5), range(1, 4)):
            if (mode and y < 2) or (not cc and a > b):
                continue
            ka, kb, ky, kc = a+1+cc, b+1, y+cc, c+2+(mode == 3)
            if max(ka, kb, ky) > 4 or kc > 5:
                continue
            if (cc and ka+ky > 7) or (mode == 3 and ky+kc > 7):
                continue
            if not mode and kc == 5:
                continue
            t = (ka-1, kb-1, kc-2)
            g = 8-sum(t)
            if g < octants(t):
                continue
            U = 51-E-a-b-y-cc
            if U-g < 6:
                continue
            ell = sum(v <= 2 for v in (ka, kb, ky))
            cost = (8715585 + 73990*(E-33) + ENDPOINT[cc][a] + ENDPOINT[0][b]
                    + ISOLATED[cc][y] + 2860*ell*(ell-1) - 88940*(c == 1))
            if cost < 10**7:
                continue
            deficit = (cost-10**7)//88940
            choices = [(mode, mode)] if mode else combinations_with_replacement(range(4), 2)
            for pair in choices:
                if not mode and pair[0] and pair[0] == pair[1]:
                    continue
                if not cc and a == b and 2 in pair and 1 not in pair:
                    continue
                if any(pair.count(i) > k for i, k in enumerate((g, *t))):
                    continue
                # A touched basis of y has contact with B at its first
                # mate exactly when y is interior and the label is nonzero.
                possibilities = []
                for i in pair:
                    qv = int(not mode and i in (1, 2))
                    values = []
                    for v, w in product(range(1, 4), repeat=2):
                        if not mode and i:
                            if v < 2 or (ka, kb, kc)[i-1]+v+1+qv > 7:
                                continue
                        if E-c-v-w+(not mode and i == 3)+1 > 30:
                            continue
                        gy = 9-ky-v-w-qv
                        if gy < octants((ky, v+qv, w)):
                            continue
                        if U-g-gy+(not i) < 6:
                            continue
                        values.append((v, w))
                    possibilities.append(values)
                key = (mode, g, t, *pair)
                for first, second in product(*possibilities):
                    mates = first + second
                    if mates.count(1) <= deficit:
                        result[key].append((y, 2-(deficit > 0), min(mates), U-g-6))
    return result


def words(mode, g, t, r, s):
    counts = [g, *t]
    counts[r] -= 1
    counts[s] -= 1
    assert min(counts) >= 0
    types = (TRIPLES, *SIDES)
    for v, w in product(types[r], types[s]):
        if mode and v != w:
            continue
        values = [-1] if mode else [int(c) for c in v if c in w]
        for rows in product(*(combinations_with_replacement(x, k)
                              for x, k in zip(types, counts))):
            labels = (v, w, *sorted(sum(rows, ())))
            if any(all(u in a for a in labels if len(a) == 3) and
                   any(all(u in a for a in labels if a in ss) for ss in SIDES)
                   for u in '0123'):
                continue
            for y in values:
                def renamed(d):
                    m = [''.join(sorted(str(int(c) ^ d) for c in x)) for x in labels]
                    return (y ^ d if y >= 0 else y,
                            *(sorted(m[:2]) if r == s else m[:2]), *sorted(m[2:]))
                if all(renamed(d) >= (y, *labels) for d in range(4)):
                    yield y, labels


def graph(mode, y, labels):
    vertices = [(int(c), j) for c in '0123' for j, w in enumerate(labels)
                if c in w and not (int(c) == y and j == 1)]

    def slot(c, j):
        return vertices.index((int(c), 0 if int(c) == y and j == 1 else j))

    classes = [[slot(c, j) for c in w] for j, w in enumerate(labels)]
    adj = {(x, z) for row in classes for x in row for z in row if x < z}
    colour = ''.join(str(c) for c, _ in vertices)
    if mode:
        p, q = classes[0][0], classes[1][0]
    else:
        p, q = vertices.index((y, 0)), -1
    return f'{encode(len(vertices), adj)} {colour} {mode} {p} {q}'


def instances():
    for key, options in sorted(profiles().items()):
        # Only pass bounds valid simultaneously for all profiles.
        y, lo, mate, gaps = zip(*options)
        extra = f'{min(y)} {min(lo)} {min(mate)} {max(gaps)}'
        for c, labels in words(*key):
            yield key, graph(key[0], c, labels) + ' ' + extra + '\n'


def compile_check(work):
    thirty.compile_check(work)
    shutil.copyfile(HERE/'edge.hpp', work/'star.hpp')
    shutil.copyfile(HERE/'edge_search.hpp', work/'star_search.hpp')
    src = work/'star.cpp'
    s = src.read_text()
    s = replace_once(s, 'Bits = 153', 'Bits = 171')
    # Replace the completed-plane demands by the actual private choices.
    start = s.index('#ifdef KS_SIGNED_ORDERS\nbool build_rows(')
    end = s.index('    stable_sort(rows.begin()', start)
    s = s[:start]+'''bool build_rows(Pattern& p,const State& root){
    p.independents(0,bit(n)-1);
    rows.clear();
    demand(p,root);
''' + s[end:]
    s = replace_once(s, '    Mask can[4]{};\n    reachable(p,state,can);', '')
    assert s.count('possible_here(p,state,can,e)') == 2
    s = s.replace('possible_here(p,state,can,e)', 'possible_here(p,state,e)')
    s = replace_once(s, 'child.select(p,e) && combine(p,child)', 'place(p,child,e)')
    s = replace_once(s, '    if(!root.init(*this))return;',
                     '    if(!root.init(*this) || !start_search(*this,root))return;')
    s = replace_once(s, 'run_representatives(*this,root);', 'search(*this,root);')
    src.write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-DKS_INTERIORS=18', '-DKS_SIGNED_ORDERS', '-DKS_PROGRESS', '-I', HERE,
                    src, '-o', work/'star'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = list(instances())
    counts = Counter((k[0], k[1]) for k, _ in data)
    assert counts == {
        (0, 1): 20, (0, 2): 79, (0, 3): 87,
        (1, 0): 2, (1, 1): 2, (1, 2): 3,
        (3, 0): 1, (3, 1): 2, (3, 2): 2,
    }
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        for tag in sorted(counts):
            records = ''.join(v for k, v in data if k[:2] == tag)
            print(tag, 'graphs', counts[tag], flush=True)
            out = subprocess.check_output([work/'star'], input=records.encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
