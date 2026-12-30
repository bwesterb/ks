"""Count flat incidence patterns and the initial positive clauses of kbH.

Use nauty geng if present, or the pure Python generator in flat-data.
With --archive, check the archived structure lists up to isomorphism.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'flat-data'))
from check import bits, canon, graphs, read


ROOT = Path(os.environ.get('KS_RESULTS', '~/ks-results')).expanduser()
LISTS = ROOT/'agents/cover31/A1/lists'


def decode(s):
    """Undirected graph6 on fewer than 63 vertices."""
    n = s[0]-63
    data = ((x-63) >> k & 1 for x in s[1:] for k in reversed(range(6)))
    g = [0]*n
    for j in range(n):
        for i in range(j):
            if next(data):
                g[i] |= 1 << j
                g[j] |= 1 << i
    return tuple(g)


def component_key(g):
    out = []
    left = (1 << len(g))-1
    while left:
        part = left & -left
        while True:
            old = part
            for v in bits(old):
                part |= g[v]
            if part == old:
                break
        left ^= part
        h = tuple(sum(1 << j for j, v in enumerate(bits(part)) if g[i] >> v & 1)
                  for i in bits(part))
        out.append(canon(h))
    return tuple(sorted(out))


def generate(t, e, use_python):
    executable = shutil.which('geng') or shutil.which('nauty-geng')
    env = os.environ.copy()
    if not executable:
        prefix = ROOT/'agents/tolerance'
        if (prefix/'bin/geng').exists():
            executable = prefix/'bin/geng'
            env['LD_LIBRARY_PATH'] = str(prefix/'lib')
    if use_python or not executable:
        for parts in graphs(t, e):
            g = []
            for part in parts:
                offset = len(g)
                g.extend(mask << offset for mask in part)
            yield tuple(g)
    else:
        data = subprocess.check_output([executable, '-qtfD3', str(t), f'{e}:{e}'], env=env)
        for s in data.splitlines():
            yield decode(s)


def archive(n, t):
    seen = set()
    with (LISTS/f's{n}.{t}').open() as f:
        for i, line in enumerate(f, 1):
            tag, order, size, rest = line.split(maxsplit=3)
            assert (tag, int(order), int(size)) == ('S', n, t)
            if max(Counter(rest.replace(',', ' ').split()).values()) <= 2:
                key = read(rest, t, n)
                assert key not in seen
                seen.add(key)
    return i, seen


def triples(t):
    """Emit the complete 30-ray set in canonical component order."""
    for parts in sorted(tuple(sorted(h)) for h in graphs(t, 3*t-30)):
        bases = []
        x = 0
        for g in parts:
            block = [[] for _ in g]
            for i, mask in enumerate(g):
                for j in bits(mask):
                    if i < j:
                        block[i].append(x)
                        block[j].append(x)
                        x += 1
            bases.extend(block)
        for b in bases:
            while len(b) < 3:
                b.append(x)
                x += 1
        row = ' '.join(','.join(map(str, b)) for b in bases)
        assert x == 30 and read(row, t, 30) == parts
        print(row)


def clauses(g):
    """Number of allowed edge variables, positive clauses and literal occurrences."""
    full = (1 << len(g))-1
    private = [3-a.bit_count() for a in g]

    @cache
    def covers(mask):
        if not mask:
            return 1
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        return private[i]*covers(rest) + sum(covers(rest ^ (1 << j)) for j in bits(g[i] & rest))

    supports = [(1 << i, p) for i, p in enumerate(private) if p]
    supports.extend(((1 << i) | (1 << j), 1)
                    for i, m in enumerate(g) for j in bits(m) if i < j)
    variables = literals = 0
    for i, (a, u) in enumerate(supports):
        near = a
        for _ in range(2):
            for v in bits(near):
                near |= g[v]
        for b, w in supports[i+1:]:
            if not near & b:
                variables += u*w
                literals += u*w*covers(full ^ a ^ b)
    count = covers(full)
    covers.cache_clear()
    return variables, count, literals


def examine(n, t, use_python, compare):
    e = 3*t-n
    loose, wedges = Counter(), Counter()
    totals = [0, 0, 0]
    keys = set()
    for g in generate(t, e, use_python):
        degrees = [m.bit_count() for m in g]
        assert len(g) == t and max(degrees) <= 3 and sum(degrees) == 2*e
        assert all((g[i] & g[j]).bit_count() <= 1-((g[i] >> j) & 1)
                   for i, j in combinations(range(t), 2))
        if compare:
            keys.add(component_key(g))
        loose[degrees.count(0)] += 1
        wedges[sum(d*(d-1)//2 for d in degrees)] += 1
        totals = [a+b for a, b in zip(totals, clauses(g))]
    count = sum(loose.values())
    assert count
    if compare:
        size, expected = archive(n, t)
        assert keys == expected and len(keys) == count
        print('archive', n, t, size, 'rows, flat part agrees up to isomorphism')
    print(n, t, count, sum(v for k, v in loose.items() if k >= 3), *totals, flush=True)
    for label, table in [('loose', loose), ('W', wedges)]:
        print(' ', label, ' '.join(f'{k}={table[k]}' for k in sorted(table)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python', action='store_true', help='force the pure Python generator')
    parser.add_argument('--archive', action='store_true', help='check the local A1 files')
    parser.add_argument('--triples', type=int, choices=range(11, 15), metavar='T',
                        help='instead print the complete 30-ray list with T bases')
    args = parser.parse_args()
    if args.triples:
        triples(args.triples)
        sys.exit(0)
    print('rays bases flat loose>=3 variables clauses literals')
    for n in (28, 29, 30):
        for t in ((12, 13) if n == 28 else (11, 12, 13, 14)):
            examine(n, t, args.python, args.archive)
