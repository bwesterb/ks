"""Recheck denominators and censoring in the local 29-ray archive."""
from collections import Counter
import gzip

from census import LISTS, ROOT, read


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    search = ROOT/'agents/ring5/SEARCH/a'
    attempts = [line.split() for line in (search/'s1.1.txt').read_text().splitlines()]
    # The earlier pool in a/final.py, before a/wide.py's later sampling scheme.
    logs = list(search.glob('s1.1.probe.*.txt')) + list(search.glob('s1.1.random.*.txt'))
    paths = [line.split() for path in logs for line in path.read_text().splitlines()]
    for t in (11, 12, 13, 14):
        source = (LISTS/f's29.{t}').read_bytes()
        other = ROOT/f'agents/cover31/P8/e_29_{t}.gz'
        assert source == gzip.decompress(other.read_bytes())
        sampled = [row for row in attempts if row[:2] == [str(t), '1']]
        hours = [max(0, float(row[4])-.07)/float(row[5])/3600 for row in paths
                 if row[:2] == [str(t), '1']]
        print('29', t, 'censored', sum(row[5] == '124' for row in sampled), '/', len(sampled),
              'paths', len(hours), 'max score', round(max(hours), 1),
              'max share %', round(100*max(hours)/sum(hours), 1))
    for t in (11, 12, 13):
        fn = ROOT/f'agents/short/AVOID/s30_{t}.txt'
        lines = fn.read_text().splitlines()
        flat = [read(line, t, 30) for line in lines if
                max(Counter(line.replace(',', ' ').split()).values()) <= 2]
        print('AVOID 30', t, 'rows', len(lines), 'flat', len(flat),
              'different flat', len(set(flat)))
    p8 = ROOT/'agents/cover31/P8'
    for line in (p8/'big.txt').read_text().splitlines():
        if line.startswith('30 '):
            _, t, _, _, count, *_ = line.split()
            with (LISTS/f's30.{t}').open() as f:
                assert sum(1 for _ in f) == int(count.split('=')[1])
            print('30', t, count, 'agrees with A1')
    for n in (29, 30):
        print('SIS', (p8/f'sis{n}.out').read_text().splitlines()[-1])
