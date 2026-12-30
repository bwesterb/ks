"""Look for a strict cycle among residual pair probabilities at a root.

Run with Python 3 and graph6 files, optionally gzipped. All operations exact.
"""
import gzip
import sys


def read_graph(record):
    words = [ord(c) - 63 for c in record.split()[0]]
    n = words.pop(0)
    if n == 63:
        n = words[0] * 4096 + words[1] * 64 + words[2]
        words = words[3:]
    assert n < 258048 and len(words) == (n * (n - 1) // 2 + 5) // 6
    edges = [set() for _ in range(n)]
    for i, (y, x) in enumerate((j, i) for i in range(n) for j in range(i)):
        if words[i // 6] & (32 >> (i % 6)):
            edges[x].add(y)
            edges[y].add(x)
    return edges


def cycle_root(edges):
    for v, neighbors in enumerate(edges):
        mate = {}
        for a in neighbors:
            for x in edges[a] - {v} - neighbors:
                for y in edges[a] & edges[x] - {v} - neighbors:
                    assert x not in mate or mate[x] == y, 'input must be squarefree'
                    mate[x] = y
        # The directed relation x -> mate(y) for unmatched edges xy is
        # strictly increasing in p_x. Delete sinks until stuck.
        todo = set(mate)
        while todo:
            new = {x for x in todo if any(y != mate[x] and mate.get(y) in todo
                                         for y in edges[x])}
            if new == todo:
                return v
            todo = new
    return None


if __name__ == '__main__':
    for name in sys.argv[1:]:
        op = gzip.open if name.endswith('.gz') else open
        with op(name, 'rt') as stream:
            results = [cycle_root(read_graph(s)) for s in stream if s.strip()]
            print(name, len(results)-results.count(None), 'excluded of', len(results))
