"""107zf. List systems of sizes 17 and 18 with multiplicity at least three."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

import four_repeats
import high_support
import vacancies

HERE = Path(__file__).resolve().parent
SIZES = ('112333333', '122233333', '222223333')


def jobs():
    data = []
    for s in SIZES:
        for masks in vacancies.shapes(tuple(map(int, s))):
            if len(masks) not in (17, 18):
                continue
            high = max(x.bit_count() for x in masks)
            if high < 3:
                continue
            row = ' '.join(map(str, (s, len(masks), *masks)))
            data.append((len(masks), -int(s), -high, row))
    assert len(data) == 3959
    for n, s, _, row in sorted(data):
        yield n, str(-s), row


def verify(log, left):
    tally = Counter()
    seen = set()
    for (n, s, row), result in zip(jobs(), log.read_text().splitlines(), strict=True):
        tag, size, state, signs, intervals, count = result.split()
        assert (tag, int(size), state) == (s, n, '20')
        for j, value in enumerate((1, count, signs, intervals)):
            tally[n,s,j] += int(value)
        seen.add(row)
    for n in (17, 18):
        for s in SIZES:
            print(n, s, *(tally[n,s,j] for j in range(4)))
    canon = runpy.run_path(str(HERE.parent/'flat-data/check.py'))['canon']
    known = {canon(g): name for name, g in [('A', high_support.A), ('B', high_support.B)]}
    assert len(known) == 2
    hits = Counter()
    for record in left.read_text().splitlines():
        label, sizes, *fields = record.split()
        assert label == 'CAND' and sizes == '122233333' and len(fields) == 36
        assert ' '.join([sizes, '18', *fields[:18]]) in seen
        graph = tuple(map(int, fields[18:]))
        hits[known[canon(graph)]] += 1
    print('positive contact graphs', sorted(hits.items()))
    assert hits['A'] and hits['B']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--check', nargs=2, type=Path, metavar=('LOG', 'LEFT'))
    args = parser.parse_args()
    if args.solver:
        four_repeats.solver(args.solver, True)
    elif args.check:
        verify(*args.check)
    else:
        for _, _, row in jobs():
            print(row)


if __name__ == '__main__':
    main()
