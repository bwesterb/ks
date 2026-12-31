"""Finite check for 056j, a three-centre path and an isolated centre."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import shutil
import subprocess
import tempfile

import star
from six import encode

HERE = Path(__file__).resolve().parent
TRIPLES = ('012', '013', '023', '123')
SIDES = (('01', '23'), ('02', '13'), ('03', '12'))


def unique_extension():
    """Deleting a fully contacting row in the 057i pattern is injective."""
    t = ('-0001.12', '0-110020', '01-200.2', '012-2001',
         '0121-02.', '.0122-11', '01.220-2', '0112.01-')
    assert all(t[x][x] == '-' for x in range(8))

    def renumber(row):
        labels = {}
        return ''.join(x if x in '.-' else str(labels.setdefault(x, len(labels)))
                       for x in row)

    seen = set()
    for y, row in enumerate(t):
        if '.' in row:
            continue
        assert sum(row.count(x) >= 2 for x in '012') >= 2
        for perm in permutations(i for i in range(8) if i != y):
            key = tuple(renumber(t[i][j] for j in perm) for i in perm)
            assert key not in seen
            seen.add(key)
    assert len(seen) == 10080
    print('Distinct labelled deletions', len(seen), flush=True)


def words(label, sides, g):
    # First word is the marked side, second and third share their normal.
    for p, h in product(SIDES[1], SIDES[label-1]):
        k = [sides[i]-(i == 1)-2*(i == label-1) for i in range(3)]
        assert min(k) >= 0
        for a, b, c in product(*(combinations_with_replacement(z, n)
                                 for z, n in zip(SIDES, k))):
            for gs in combinations_with_replacement(TRIPLES, g):
                w = (p, h, h, *sorted(a+b+c+gs))
                if not all(x in w for row in SIDES for x in row):
                    continue
                least = True
                for d in (1, 2, 3):
                    m = [''.join(sorted(str(int(c) ^ d) for c in x)) for x in w]
                    if (*m[:3], *sorted(m[3:])) < w:
                        least = False
                if least:
                    yield w


def graph(label, w):
    vertices = [(int(c), j) for c in '0123' for j, v in enumerate(w) if c in v]
    adj = {(x, y) for x, (_, a) in enumerate(vertices)
           for y, (_, b) in enumerate(vertices) if x < y and a == b}
    colour = ''.join(str(c) for c, _ in vertices)
    p, h, h2 = [next(i for i, (_, a) in enumerate(vertices) if a == j)
                for j in range(3)]
    return f'{encode(len(vertices), adj)} {colour} {label} {p} {h} {h2}\n'


def instances():
    for label in (1, 2, 3):
        for sides in product((2, 3), repeat=3):
            g = 8-sum(sides)
            if g in (0, 1) and sides[label-1] == 3:
                for w in words(label, sides, g):
                    yield (label, sides), graph(label, w)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    unique_extension()
    records = list(instances())
    counts = Counter(t for t, _ in records)
    for t, count in sorted(counts.items()):
        print(t, count, flush=True)
    assert sorted(counts.values()) == [1, 1, 2, 2, 2, 2, 2, 4, 4]
    data = ''.join(line for _, line in records)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        # Quoted includes in the generated C++ find these copies first.
        shutil.copyfile(HERE/'last.hpp', work/'star.hpp')
        shutil.copyfile(HERE/'last_search.hpp', work/'star_search.hpp')
        star.compile_star(work)
        out = subprocess.check_output([work/'star'], input=data.encode('ascii'))
        if out:
            print(out[:2000].decode('ascii'))
            raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
