"""107zg. The remaining four-mark diagrams on nine bases."""
import argparse
from collections import Counter
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[1]/'matching-cuts'
sys.path.insert(0, str(SOURCE))
import vacancies

SIZES = '222233333'


def jobs():
    # The five-copy budget in shapes includes all required excesses 0 to 3.
    jobs = [(len(m), m) for m in vacancies.shapes(tuple(map(int, SIZES))) if len(m) >= 20]
    assert Counter(n for n, _ in jobs) == {20:66, 21:16, 22:3, 23:1}
    return sorted(jobs)


def solver(target):
    source = (SOURCE/'vacancies.cpp').read_text()
    n = 't==9 && n>=13 && n<=18'
    q = 'int left=2*popcount(support[v]);'
    assert source.count(n) == source.count(q) == 1
    source = source.replace(n, 't==9 && n>=20 && n<=23')
    source = source.replace(q, 'int left=1+2*popcount(support[v]);')
    target.write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.solver:
        solver(args.solver)
        return
    if not args.check:
        for n, masks in jobs():
            print(SIZES, n, *masks)
        return
    tally = Counter()
    for (n, _), line in zip(jobs(), args.check.read_text().splitlines(), strict=True):
        tag, size, state, signs, intervals, count = line.split()
        assert (tag, int(size), state) == (SIZES, n, '20')
        for j, value in enumerate((1, count, signs, intervals)):
            tally[n,j] += int(value)
    for n in range(20, 24):
        print(n, *(tally[n,j] for j in range(4)))


if __name__ == '__main__':
    main()
