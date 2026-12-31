"""Verify 059d, extending the seven- and eight-pair exclusions through order 31."""
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

import eight
import seven
from seven import HERE, ROOT, build, contradicted


def join(work, source, inside, outside, expected, *flags):
    build(HERE/'eight.cpp', work/'join', '-DKS_ORDER31', *flags)
    result = subprocess.run([work/'join', outside], input=inside,
                            capture_output=True, check=True)
    print(source, result.stderr.decode(), sep='\n', end='', flush=True)
    assert not result.stdout
    assert result.stderr.decode().splitlines() == expected


def first(work):
    rows = []
    forms = '\n'.join(seven.patterns(work, rows))+'\n*\n'
    assert len(rows) == 3
    outside = work/'seven.g6'
    outside.write_text('\n'.join(rows)+'\n')
    build(HERE/'terminals.cpp', work/'test', '-DKS_ORDER31')
    with (work/'inside').open('wb') as f:
        f.write(forms.encode())
        f.flush()
        subprocess.run([work/'covered', '--list', '17'], stdout=f, check=True)
    with (work/'inside').open('rb') as f:
        rows = subprocess.check_output([work/'test'], stdin=f, text=True).splitlines()
    assert rows.pop() == 'count 5783223'
    graphs = [list(map(int, row.split())) for row in rows]
    assert Counter(map(len, graphs)) == {13:3, 14:22, 15:177, 16:618, 17:1247}
    last = [g for g in graphs if not contradicted(g)]
    assert last == [[286,1125,4099,10257,9,8770,34,7936,641,416,2178,1160,24708,20520,12288]]
    inside = (' '.join(map(str, last[0]))+'\n').encode()
    join(work, 'Seven pairs', inside, outside, [
        'graphs, matchings, partitions 3 45 61',
        'cores, supports, maps, candidates 1 338 48 48',
        '31 48'], '-DKS_SEVEN')


def second(work):
    eight.generator(work)
    outside = work/'eight.g6'
    with outside.open('wb') as f:
        subprocess.run([work/'gen'], stdout=f, check=True)
    inside = subprocess.check_output([work/'covered', '--list', '15'])
    assert len(inside.splitlines()) == 63061
    join(work, 'Eight pairs', inside, outside, [
        'graphs, matchings, partitions 2694 52525 112102',
        'cores, supports, maps, candidates 63037 174256 9179051 7323669',
        '28 12', '29 4225', '30 93830', '31 7225602'])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(ROOT/'connectivity'/'low_degree_mates.cpp', work/'covered')
        first(work)
        second(work)
    print('All candidates refuted')
