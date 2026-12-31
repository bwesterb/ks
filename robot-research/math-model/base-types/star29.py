"""Finite check for 056g, adapting 056f to one more repeated ray."""
from itertools import combinations, product
from pathlib import Path
import shutil
import subprocess
import tempfile

import star
from six import encode, symmetries

HERE = Path(__file__).resolve().parent
INTERIOR, TWO_SIDES, WING = range(3)


def label(word):
    return int(word[0]) ^ int(word[1]) if len(word) == 2 else 0


def transform(pi, perm, vertex):
    colour, occurrences = vertex
    return pi[colour], tuple(sorted(perm[j] for j in occurrences))


def witnesses(words, vertices, sym, mode, marked):
    """As in 056f, quotient one extra contact per unpaired side."""
    if sum(len(w) == 3 for w in words) != 4:
        return
    assert mode != TWO_SIDES
    stab = []
    for pi, perm in sym:
        if pi[0] != 0 or (mode == WING and perm[marked] != marked):
            continue
        moved = [transform(pi, perm, x) for x in vertices]
        if sorted(moved) != vertices:
            continue
        order = tuple(pi.index(i)-1 for i in (1, 2, 3))
        image = [vertices.index(x) for x in moved]
        stab.append((order, image))
    side = {label(w): j for j, w in enumerate(words) if label(w)}
    opts = []
    for i in (1, 2, 3):
        j = side[i]
        if mode == WING and j == marked:
            opts.append([-1])
        else:
            opts.append([x for x, (c, at) in enumerate(vertices)
                         if j not in at and str(c) in words[j]])

    def least(t):
        return min(tuple(image[t[k]] if t[k] >= 0 else -1 for k in order)
                   for order, image in stab)

    for t in product(*opts):
        if least(t) != t:
            continue
        forbidden = [sum(1 << x for x in opts[k]
                         if x >= 0 and least(t[:k]+(x,)+t[k+1:]) < t) for k in range(3)]
        yield (*t, *forbidden)


def record(words, vertices, sym, mode, marked):
    edges = {(x, y) for x, (_, a) in enumerate(vertices)
             for y, (_, b) in enumerate(vertices) if x < y and set(a) & set(b)}
    g = encode(len(vertices), edges)
    colours = ''.join(str(c) for c, _ in vertices)
    roots = list(witnesses(words, vertices, sym, mode, marked))
    end = 0 if mode == INTERIOR else next(i for i, (_, t) in enumerate(vertices)
                                         if marked in t)
    lines = [f'{g} {colours} {mode} {end} {len(roots)}']
    for r in roots:
        lines.append(' '.join(map(str, r)))
    return '\n'.join(lines)+'\n'


def instances(words):
    sym = list(symmetries(words))
    vertices = [(int(c), (j,)) for c in '0123' for j, w in enumerate(words) if c in w]

    for x, y in combinations(vertices, 2):
        c, (a,) = x
        d, (b,) = y
        if c != d or (label(words[a]) and label(words[a]) == label(words[b])):
            continue
        repeated = (c, (a, b))
        if any(transform(pi, perm, repeated) < repeated for pi, perm in sym):
            continue
        merged = sorted([repeated] + [v for v in vertices if v not in (x, y)])
        yield INTERIOR, record(words, merged, sym, INTERIOR, None)

    for j, w in enumerate(words):
        if not label(w) or any(perm[j] < j for _, perm in sym):
            continue
        if words.count(w) == 2:
            yield TWO_SIDES, record(words, vertices, sym, TWO_SIDES, j)
        yield WING, record(words, vertices, sym, WING, j)


def inputs():
    data = [[], [], []]
    counts = [(5, 0, 2), (8, 0, 2), (12, 1, 2), (16, 0, 3),
              (14, 0, 2), (7, 0, 1), (8, 0, 1)]
    for i, words in enumerate(star.forms()):
        totals = [0]*3
        for mode, line in instances(words):
            data[mode].append(line)
            totals[mode] += 1
        assert tuple(totals) == counts[i]
    return data


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = inputs()
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        # Quoted includes in the generated C++ find these copies first.
        shutil.copyfile(HERE/'star29.hpp', work/'star.hpp')
        shutil.copyfile(HERE/'star29_search.hpp', work/'star_search.hpp')
        star.compile_star(work)
        for tag, records in zip(('interior', 'two sides', 'wing'), data):
            print(tag, 'graphs', len(records), flush=True)
            out = subprocess.check_output([work/'star'], input=''.join(records).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
