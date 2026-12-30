"""Small 2-types used in 051. Standard library and a C++20 compiler."""
from pathlib import Path
import os
import subprocess
import tempfile


def implications(g):
    n = g[0]-63
    bits = iter((c-63) >> k & 1 for c in g[1:] for k in range(5, -1, -1))
    edges = [(i, j) for j in range(n) for i in range(j) if next(bits)]
    adj = [0]*n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    if min(x.bit_count() for x in adj) < 2:
        return None
    cover = [(1 << i) | (1 << j) | (adj[i] & adj[j])
             for i, j in edges if adj[i] & adj[j]]
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    always = [(1 << n)-1]*n
    for s in range(1 << n):
        if all(s & t for t in cover) and all(s & p != p for p in pairs):
            for i in range(n):
                if s >> i & 1:
                    always[i] &= s
    return sum(x.bit_count()-1 for x in always)


if __name__ == '__main__':
    source = Path(__file__).resolve().parents[1]/'interior/generate.cpp'
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'graphs'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O2', '-std=c++20',
                        '-DKS_INTERIORS=10', source, '-o', exe], check=True)
        graphs = subprocess.check_output([exe], stderr=subprocess.DEVNULL)
    for n in range(3, 11):
        counts = [implications(g) for g in graphs.splitlines() if g[0]-63 == n]
        found = [i for i in counts if i is not None]
        print(n, len(found), sum(found))
        assert sum(found) == int(n == 10)
