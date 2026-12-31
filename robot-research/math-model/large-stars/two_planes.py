"""057zm. The graphs on nine rays outside two perpendicularity planes."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x -= y


def canonical(g):
    """Refine by neighbour counts, then individualise in one small cell."""
    def visit(cells):
        while True:
            new = []
            for c in cells:
                bins = {}
                for i in bits(c):
                    key = tuple((g[i] & d).bit_count() for d in cells)
                    bins[key] = bins.get(key, 0) | (1 << i)
                new.extend(bins[k] for k in sorted(bins))
            if new == cells:
                break
            cells = new
        if len(cells) == len(g):
            return tuple(sum(1 << j for j, d in enumerate(cells)
                             if g[v.bit_length()-1] & d) for v in cells)
        _, i = min((c.bit_count(), k) for k, c in enumerate(cells) if c.bit_count() > 1)
        c = cells[i]
        best = None
        for v in bits(c):
            # Swapping these two vertices preserves the graph and cells.
            if any(not (g[v] ^ g[u]) & ~((1 << v) | (1 << u))
                   for u in bits(c & ((1 << v)-1))):
                continue
            z = visit(cells[:i]+[1 << v, c ^ (1 << v)]+cells[i+1:])
            if best is None or z < best:
                best = z
        return best
    return visit([(1 << len(g))-1])


def extend(g):
    """Add a vertex. Its neighbours must have disjoint prior neighbourhoods."""
    n = len(g)

    def add(i, t, covered):
        yield tuple(g[j] | ((t >> j & 1) << n) for j in range(n))+(t,)
        for j in range(i, n):
            if covered & g[j]:
                continue
            yield from add(j+1, t | (1 << j), covered | g[j])
    yield from add(0, 0, 0)


def generate():
    graphs = {()}
    for n in range(1, 10):
        graphs = {canonical(h) for g in graphs for h in extend(g)}
        print(n, len(graphs), sum(1 for g in graphs if 0 not in g), flush=True)
    return ''.join(' '.join(map(str, g))+'\n' for g in sorted(graphs) if 0 not in g)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    profiles = ['11-0', '11-1', '10-0', '10-1']
    rows = generate().encode('ascii')
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        for tag in sys.argv[1:] or profiles:
            assert tag in profiles
            degree, axis = tag.split('-')
            subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                            '-I', HERE.parent, f'-DDEG={degree}', f'-DAXIS={axis}',
                            HERE/'two_planes.cpp', '-o', work/'check'], check=True)
            subprocess.run([work/'check'], input=rows, check=True)


if __name__ == '__main__':
    main()
