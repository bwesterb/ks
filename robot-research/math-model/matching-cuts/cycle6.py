"""Six bases in a cycle and six isolated bases on 30 rays. See 090b."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import tempfile

import strongest
from ordinary_pair import TRIPLES, label
WORDS = sorted((*TRIPLES,'01','23','02','13','03','12'))


def choices():
    # The three successive non-wing bases are A, B, C with A = 01
    # and C = 02. Their intersections with B have octants i and j.
    for i in '01':
        for j in '02':
            if i == j:
                continue
            for b in WORDS:
                if i not in b or j not in b or label(b) in (1,2):
                    continue
                for loose in combinations_with_replacement(WORDS,6):
                    ws = ('01',b,'02') + loose
                    if any(sum(label(v) == t for v in ws) not in (1,2,3) for t in (1,2,3)):
                        continue
                    if any(all(u in v for v in ws if label(v) in (0,t))
                           for u in '0123' for t in (1,2,3)):
                        continue
                    yield i,j,b,loose


def canonical(i,j,b,loose):
    def tr(w):
        return ''.join(sorted(w.translate(str.maketrans('12','21'))))
    return min((i,j,b,loose),(tr(j),tr(i),tr(b),tuple(sorted(map(tr,loose)))))


def encode(i,j,b,loose):
    words = ('01',b,'02') + loose
    # Give an interior its number at first occurrence within its octant.
    colours = ''
    loc = {}
    for c in '0123':
        for h,w in enumerate(words):
            if c not in w:
                continue
            if (h,c) == (1,i) or (h,c) == (2,j):
                loc[h,c] = loc[h-1,c]
            else:
                loc[h,c] = len(colours)
                colours += c
    n = len(colours)
    bases = [[27,28,29],[27,n,n+1],[28,n+2,n+3]]
    normals = [-1,1,-2,2]
    for h,w in enumerate(words):
        base = [loc[h,c] for c in w]
        if h in (0,2):
            base.append(n+h+1)
        elif len(w) == 2:
            base.append(n+len(normals))
            normals.append(label(w) if '0' in w else -label(w))
        assert len(base) == len(set(base)) == 3
        bases.append(base)
    assert n+len(normals) == 27 and len(bases) == 12
    slots = sum(bases,[])
    assert set(slots) == set(range(30)) and Counter(Counter(slots).values()) == {1:24,2:6}
    return [30,14,n,27,colours,*normals,1,2,3,*slots]


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all',action='store_true',help='omit the six-side bound of 090')
    parser.add_argument('--emit',action='store_true',help='emit the starting forms')
    args = parser.parse_args()
    plans = {canonical(*q) for q in choices()}
    data = [encode(*q) for q in sorted(plans)]
    assert len(plans) == 1293
    assert Counter(row[2] for row in data) == {16:6,17:64,18:173,19:309,20:386,21:258,22:97}
    if not args.all:
        data = [row for row in data if row[2] <= 19]
        assert len(data) == 552
    if args.emit:
        for row in data:
            print(*row)
        return
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        strongest.build(work,strongest.solver())
        with (work/'data').open('w+',encoding='ascii') as f:
            for row in data:
                print(*row,file=f)
            f.seek(0)
            subprocess.run([work/'flat'],stdin=f,check=True)


if __name__ == '__main__':
    main()
