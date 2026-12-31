"""Finite check for 056m. Two bowties and five loose bases outside the chosen wing."""
from collections import Counter
from itertools import combinations_with_replacement, product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import thirty
from last import SIDES, TRIPLES
from six import encode, replace_once

HERE = Path(__file__).resolve().parent


def label(word):
    return int(word[0]) ^ int(word[1]) if len(word) == 2 else 0


def bowties():
    # c = -1 denotes a repeated normal. Otherwise c is the octant
    # of the interior centre shared between the two words.
    for sides in SIDES:
        for a in sides:
            yield -1, a, a
    for a, b in combinations_with_replacement(sum(SIDES, ()) + TRIPLES, 2):
        if label(a) == label(b):
            continue
        for c in set(a) & set(b):
            yield int(c), a, b


def canonical(record):
    pair, loose = record
    result = record
    for switch, d in product((False, True), range(4)):
        def f(c):
            return ((5-c if switch and c >= 2 else c) ^ d) if c >= 0 else c

        def g(w):
            return ''.join(sorted(str(f(int(c))) for c in w))

        image = (tuple(sorted((f(c), *sorted((g(u), g(v)))) for c, u, v in pair)),
                 tuple(sorted(g(w) for w in loose)))
        result = min(result, image)
    return result


def records():
    taken = set()
    for pair in combinations_with_replacement(sorted(bowties()), 2):
        both = [a for c, u, v in pair for a in (u, v)]
        count = Counter(map(label, both))
        repeated = Counter(label(a) for c, a, b in pair if c == -1)
        p = sum(c != -1 for c, _, _ in pair)
        for g in (0, 1):
            if count[0] > g or (g and p == 0):
                continue
            for s in product((2, 3, 4), repeat=3):
                if sum(s) != 9-g or s[1] > s[2]:
                    continue
                if any(s[i-1] < max(count[i], 2+repeated[i]) for i in (1, 2, 3)):
                    continue
                if s[2] == 4 and p:
                    continue
                if s[0] == 4:
                    marks = sum(label(w) == 1 for c, a, b in pair if c != -1
                                for w in (a, b))
                    if marks > 1 or (marks and repeated[1]):
                        continue
                target = (g, *s)
                pools = [combinations_with_replacement(row, target[i]-count[i])
                         for i, row in enumerate((TRIPLES, *SIDES))]
                for groups in product(*pools):
                    loose = tuple(sorted(sum(groups, ())))
                    if set(sum(SIDES, ())) - set(both + list(loose)):
                        continue
                    record = canonical((pair, loose))
                    if record not in taken:
                        taken.add(record)
                        yield (g, p, s, repeated[1]), record


def graph(record):
    pair, loose = record
    groups = []
    for c, u, v in pair:
        i = len(groups)
        for w in (u, v):
            j = len(groups)
            groups.append([(int(z), i if int(z) == c else j) for z in w])
    for w in loose:
        j = len(groups)
        groups.append([(int(z), j) for z in w])
    verts = sorted(set(sum(groups, [])))
    colour = ''.join(str(c) for c, _ in verts)
    masks = [sum(1 << verts.index(v) for v in group) for group in groups]
    edges = {(y, x) for x in range(len(verts)) for y in range(x)
             if any((m >> x) & (m >> y) & 1 for m in masks)}
    return f'{encode(len(verts), edges)} {colour} ' + ' '.join(map(str, masks)) + '\n'


def compile_check(work):
    thirty.compile_check(work)
    for name in ('star.hpp', 'star_search.hpp'):
        shutil.copyfile(HERE/('three_'+name), work/name)
    h = work/'log_order.hpp'
    h.write_text(replace_once(h.read_text(), 'MaxEdges=45', 'MaxEdges=60'))
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-DKS_INTERIORS=18', '-DKS_SIGNED_ORDERS', '-DKS_PROGRESS', '-I', HERE,
                    work/'star.cpp', '-o', work/'three'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = list(records())
    counts = Counter((k[0], k[1]) for k, _ in data)
    assert counts == {(0, 0): 13, (0, 1): 46, (0, 2): 91,
                      (1, 1): 210, (1, 2): 890}
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        for tag in sorted(set(k for k, _ in data)):
            jobs = [graph(r) for k, r in data if k == tag]
            print(tag, len(jobs), flush=True)
            out = subprocess.check_output([work/'three'], input=''.join(jobs).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
