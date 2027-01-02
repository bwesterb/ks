"""107ze. Search for failure of the five-mark matching condition at thirty."""
import argparse
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess as sp

from few_marks import MOD, bench, build


def cases():
    check = runpy.run_path(str(MOD/'flat-data/check.py'))
    patterns = sorted(tuple(sorted(G)) for G in check['graphs'](13, 9))
    assert len(set(patterns)) == len(patterns) == 218
    for i, G in enumerate(patterns, 1):
        bases = []
        j = 0
        for g in G:
            b = [[] for _ in g]
            for u, adj in enumerate(g):
                for v in range(u):
                    if adj & (1 << v):
                        b[u].append(j)
                        b[v].append(j)
                        j += 1
            bases += b
        assert j == 9
        d = Counter(map(len, bases))
        for b in bases:
            while len(b) < 3:
                b.append(j)
                j += 1
        assert j == 30
        line = ' '.join(','.join(map(str, b)) for b in bases)
        assert check['read'](line, 13, 30) == G
        yield i, line, d[3], d[0]


def run(program, line, cap):
    # choices.run whole-pattern settings, changing only the order to 30.
    args = ('30 -T -ri 50 -lo 1 -lt 1000 -M 8192 -4 6 -ring 30,12 -pick 3 '
            '-mc 3,12 -req 3,5,99 -reqf 1,1,300,0,7,16 -s 10').split()
    args[args.index('-M')+1] = str(cap)
    start = bench.cpu()
    p = sp.run([program, *args, '-f', '/dev/stdin'], text=True, input='S 30 13 '+line+'\n',
               env={'LC_ALL':'C', 'CHAIN':'1', 'BOUNDARY':'3'}, capture_output=True)
    elapsed = round(bench.cpu()-start, 2)
    if p.returncode or ' structures=1 ' not in p.stderr or ' hard=0 ' not in p.stderr:
        raise RuntimeError(p.stderr)
    conf = int(re.search(r'^WORK conf=(\d+)', p.stderr, re.MULTILINE)[1])
    assert not p.stdout and ' candidates=0 hard=' in p.stderr
    return conf, elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    parser.add_argument('--build', type=Path, metavar='PREFIX')
    parser.add_argument('--cap', type=int, default=6000000)
    args = parser.parse_args()
    root = args.work.resolve()
    if args.build:
        build(root, args.build.resolve())
    done, conflicts = Counter(), Counter()
    for i, line, f, j in cases():
        if f:
            continue
        count, elapsed = run(root/'low', line, args.cap)
        print(i, j, count, elapsed, flush=True)
        done[j] += 1
        conflicts[j] += count
    assert sum(done.values()) == 30
    for j in sorted(done):
        print('isolated', j, 'lines', done[j], 'conflicts', conflicts[j])


if __name__ == '__main__':
    main()
