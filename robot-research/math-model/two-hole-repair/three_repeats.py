"""107z. Check nine available lists with exactly three repeated rays."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/'matching-cuts'
sys.path.insert(0, str(SOURCE))
from nine_paths import diagrams


def families():
    for bags in diagrams():
        if sum(n-1+c for n,c,t in bags) != 3:
            continue
        paths = tuple(sorted([t for n,c,t in bags], key=lambda p: (-len(p), p)))
        if paths.count((2,)) < 2:
            continue
        if any(1 in p for p in paths if len(p) > 1):
            continue
        yield (), paths
    for t in product(range(1,4), repeat=8):
        if sum(t) != 19 or t[:3] != tuple(sorted(t[:3])) or t[3:] != tuple(sorted(t[3:])):
            continue
        if t[:3].count(3) < 2 or 1 in t[:3] or t[3:].count(2) < 2:
            continue
        yield tuple((x,) for x in t[:3]), tuple((x,) for x in t[3:])


def row(arms, paths):
    tags = []
    edges = []

    def extend(path, last=None):
        for weight in path:
            k = len(tags)
            if last is not None:
                edges.append((last, k))
            tags.append(weight)
            last = k

    if arms:
        tags.append(3)
        for arm in arms:
            extend(arm, 0)
    for p in paths:
        extend(p)
    assert len(tags) == 9 and sum(tags) == 22 and len(edges) == 3
    rank = sorted(range(9), key=tags.__getitem__)
    pos = [rank.index(i) for i in range(9)]
    deg = Counter(v for e in edges for v in e)
    masks = [(1 << pos[x]) | (1 << pos[y]) for x,y in edges]
    for i in range(9):
        assert tags[i] >= deg[i]
        masks.extend([1 << pos[i]]*(tags[i]-deg[i]))
    sizes = ''.join(str(tags[i]) for i in rank)
    assert len(masks) == 19
    return ' '.join(map(str, [sizes, len(masks), *sorted(masks)]))


def solver(target):
    source = (SOURCE/'vacancies.cpp').read_text()
    n = 't==9 && n>=13 && n<=18'
    hook = '        if(t==9)bound();'
    assert source.count(n) == source.count(hook) == 1
    source = source.replace(n, 't==9 && n==19')
    added = (HERE/'two_doubles.inc').read_text()
    target.write_text(source.replace(hook, added+'\n'+hook))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.solver:
        solver(args.solver)
        return
    jobs = sorted(families())
    assert len(jobs) == 38
    if not args.check:
        for A, P in jobs:
            print(row(A, P))
        return
    tally = Counter()
    for (A, P), line in zip(jobs, args.check.read_text().splitlines(), strict=True):
        s, n, z, signs, intervals, count = line.split()
        assert (s,n,z) == (row(A, P).split()[0], '19', '20')
        kind = 'star' if A else ''.join(str(len(p)) for p in P if len(p)>1)
        for j, v in enumerate([1, count, signs, intervals]):
            tally[kind,j] += int(v)
    for kind in sorted(set(k for k,j in tally)):
        print(kind, *(tally[kind,j] for j in range(4)))


if __name__ == '__main__':
    main()
