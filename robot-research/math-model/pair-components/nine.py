"""Join the two graph families and verify the counts of 059c and 059e."""
from argparse import ArgumentParser
from collections import Counter
from itertools import islice
from pathlib import Path
import subprocess
import tempfile

import eight


def integers(line, prefix):
    assert line.startswith(prefix)
    return list(map(int, line[len(prefix):].split()))


def batches(stream):
    while data := list(islice(stream, 80000)):
        yield data


def verify(work, family, save, read, through31):
    limit = 31 if through31 else 30
    flags = ['-DKS_NINE']
    if through31:
        flags.append('-DKS_ORDER31')
    eight.build(eight.ROOT/'connectivity'/'low_degree_mates.cpp', work/'covered')
    eight.build(eight.ROOT/'active-extension'/'filter.cpp', work/'filter')
    eight.build(eight.HERE/'eight.cpp', work/'test', *flags)
    core = subprocess.check_output([work/'covered', '--list', str(limit-18)])
    assert len(core.splitlines()) == (1658 if through31 else 379)
    stats = [0]*(13 if through31 else 10)
    sign, intervals = Counter(), Counter()
    for i, batch in enumerate(batches(family)):
        stem = f'g{i:02d}'
        if read:
            log = (read/(stem+'.log')).read_bytes()
            out = (read/(stem+'.out')).read_bytes()
        else:
            part = work/'part'
            part.write_bytes(b''.join(batch))
            test = subprocess.run([work/'test', part], input=core,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
            out, log = test.stdout, test.stderr
            if save:
                (save/(stem+'.out')).write_bytes(out)
                (save/(stem+'.log')).write_bytes(log)
        a,b,c,*rows = log.decode().splitlines()
        subtotal = integers(a, 'graphs, matchings, partitions ')
        assert len(subtotal) == 3 and subtotal[0] == len(batch)
        subtotal += integers(b, 'short lists ')
        h, supports, maps, candidates = integers(c, 'cores, supports, maps, candidates ')
        assert (h, supports) == ((1657, 7060) if through31 else (378, 1315))
        subtotal += [maps, candidates]
        stats = [x+y for x,y in zip(stats, subtotal, strict=True)]
        rejected = Counter(dict(tuple(map(int, line.split())) for line in rows))
        sign.update(rejected)
        for line in out.splitlines():
            n, *g = map(int, line.split())
            assert n == len(g) and n <= limit
            intervals[n] += 1
        left = len(out.splitlines())
        assert candidates == rejected.total()+left
        if left:
            answer = subprocess.check_output([work/'filter', '1'], input=out)
            assert answer == f'total {left}\n'.encode(), answer
        print(stem, stats[0], stats[-1], intervals.total(), flush=True)
    print('graphs, matchings, partitions', *stats[:3])
    print('short lists', *stats[3:-2])
    print('maps, candidates', *stats[-2:])
    print('sign exclusions', sorted(sign.items()))
    print('interval exclusions', sorted(intervals.items()))
    assert stats[:8] == [4844120, 122847522, 569943328, 4465, 45273, 333796,
                         1700050, 6684936]
    signs = {27:86, 28:3258, 29:36306, 30:804654}
    residual = {30:48}
    if through31:
        assert stats[8:] == [18762197, 20590496, 4098072, 222148449, 20599244]
        signs[31] = 19754251
        residual[31] = 641
    else:
        assert stats[8:] == [3290326, 844352]
    assert sign == signs and intervals == residual
    assert stats[-1] == sign.total()+intervals.total()


def main():
    parser = ArgumentParser()
    parser.add_argument('--through31', action='store_true', help='include the thirteenth inside ray')
    parser.add_argument('--graphs', type=Path, help='reuse the outside graph6 file')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--save', type=Path, help='save per-batch logs and sign survivors')
    options.add_argument('--read', type=Path, help='only recheck saved counts and interval exclusions')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.save:
            args.save.mkdir(exist_ok=True)
        graphs = args.graphs
        if not graphs:
            graphs = work/'graphs'
            eight.generator(work, pairs=9)
            with graphs.open('wb') as out:
                subprocess.run([work/'gen'], stdout=out, check=True)
        with graphs.open('rb') as family:
            verify(work, family, args.save, args.read, args.through31)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
