"""Run 047b after verify.py. Uses Python 3 and a C++20 compiler with uint128."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

import completion

HERE = Path(__file__).resolve().parent


def run(stage, folder, data=b''):
    program = folder/stage
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                    '-DKS_INTERIORS=12', str(HERE/(stage+'.cpp')),
                    '-o', str(program)], check=True)
    return subprocess.run([str(program)], input=data,
                          stdout=subprocess.PIPE, check=True).stdout


def plane_graph(line):
    """Include just the enforced relations, with no distinctness assumption."""
    _, octants, graph, *equalities = line.split()
    c = list(map(int, octants))
    n = len(c)
    assert len(equalities) == 3

    def pairs(bits):
        z = int(bits)
        for b in range(n):
            for a in range(b):
                if z & 1:
                    yield a, b
                z >>= 1
        assert z == 0

    # Start with interiors and axes.
    edges = list(pairs(graph))+list(combinations(range(n, n+3), 2))
    order = n+3
    for i, mask in enumerate(equalities, 1):
        classes = [{j} for j in range(n)]
        for a, b in pairs(mask):
            joined = classes[a] | classes[b]
            for j in joined:
                classes[j] = joined
        for a, group in enumerate(classes):
            if a != min(group) or len(group) < 2:
                continue
            # One normal per occurring sign of the class. The two
            # normals of a mixed class are a perpendicular pair.
            start = order
            for sign in [True, False]:
                members = [x for x in group if (c[x] in (0, i)) == sign]
                if members:
                    edges.append((order, n+i-1))
                    edges.extend((x, order) for x in members)
                    order += 1
            if order == start+2:
                edges.append((start, start+1))
    adj = [0]*order
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return ' '.join(map(str, [order]+adj))+'\n'


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        graphs = run('generate', folder)
        assert len(graphs.splitlines()) == 126864
        assert all(g[0] == 63+12 for g in graphs.splitlines())
        rows = run('relations', folder, graphs).decode('ascii').splitlines()
        assert len(rows) == 72911
        plane = ''.join(plane_graph(line) for line in rows).encode('ascii')
        passed = list(map(int, run('planes', folder, plane).split()))
        print("Rows surviving intervals", passed)
        cases = Counter(completion.identify(rows[i]) for i in passed)
        print("Completions", dict(cases))
        assert cases == {'ck31': 1, 'peres33': 1}


if __name__ == '__main__':
    main()
