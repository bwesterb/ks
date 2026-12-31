"""Finite check for 056h, a four-centre path at eleven bases."""
from collections import Counter
from itertools import permutations, product, combinations_with_replacement
from pathlib import Path
import shutil
import subprocess
import tempfile

import star
from six import encode

HERE = Path(__file__).resolve().parent
TRIPLES = ('012', '013', '023', '123')
SIDES = (('01', '23'), ('02', '13'), ('03', '12'))


def label(word):
    return int(word[0]) ^ int(word[1])


def canonical(words, a, b):
    # The first two words mark the two sides meeting the wings.
    # Label 3 is fixed. Swap 1 and 2 only if their counts agree.
    for pi in permutations(range(4)):
        if pi[0] ^ pi[3] != 3 or (a < b and pi[0] ^ pi[1] != 1):
            continue
        moved = [''.join(sorted(str(pi[int(c)]) for c in w)) for w in words]
        key = (*sorted(moved[:2], key=label), *sorted(moved[2:]))
        if key < words:
            return False
    return True


def forms():
    for a, b, c in product((2, 3), repeat=3):
        g = 8-a-b-c
        if a > b or g < 0:
            continue
        for p, q in product(SIDES[0], SIDES[1]):
            for ax, bx, cx in product(*(combinations_with_replacement(z, k)
                                        for z, k in zip(SIDES, (a-1, b-1, c)))):
                for gs in combinations_with_replacement(TRIPLES, g):
                    edges = ((p,)+ax, (q,)+bx, cx)
                    if any(all(t in w for w in gs)
                           and any(all(t in w for w in side) for side in edges)
                           for t in '0123'):
                        continue
                    words = (p, q, *sorted(ax+bx+cx+gs))
                    if canonical(words, a, b):
                        yield (a, b, c), words


def graph(words):
    vertices = [(int(c), j) for c in '0123' for j, w in enumerate(words) if c in w]
    adj = {(x, y) for x, (_, a) in enumerate(vertices)
           for y, (_, b) in enumerate(vertices) if x < y and a == b}
    colour = ''.join(str(c) for c, _ in vertices)
    end1, end2 = [next(i for i, (_, a) in enumerate(vertices) if a == j)
                  for j in range(2)]
    return f'{encode(len(vertices), adj)} {colour} {end1} {end2}\n'


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    counts = {(3, 3, 2): 3, (2, 3, 3): 4, (2, 3, 2): 8,
              (2, 2, 3): 6, (2, 2, 2): 10}
    data = list(forms())
    assert Counter(t for t, _ in data) == counts
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        # Quoted includes in the generated C++ find these copies first.
        shutil.copyfile(HERE/'path.hpp', work/'star.hpp')
        shutil.copyfile(HERE/'path_search.hpp', work/'star_search.hpp')
        star.compile_star(work)
        for tag, count in counts.items():
            print(tag, 'graphs', count, flush=True)
            cases = ''.join(graph(w) for k, w in data if k == tag)
            out = subprocess.check_output([work/'star'], input=cases.encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
