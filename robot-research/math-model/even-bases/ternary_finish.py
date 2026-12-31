"""057zzav. Three perpendicular transversals after the path tests."""
from itertools import combinations
import sys


def check(s):
    n = s[0] - 63
    assert len(s) == 1 + (n*(n-1)+11)//12
    g = [set() for _ in range(n)]
    for bit, (i, j) in enumerate((i, j) for i in range(n) for j in range(i)):
        if (s[1 + bit//6] - 63) & (32 >> (bit % 6)):
            g[i].add(j)
            g[j].add(i)
    for x, y, z in combinations(range(n), 3):
        targets = {x, y, z}
        if min(len(g[v]) for v in targets) < 6:
            continue
        found = {}
        for a in g[x] - targets:
            for b in (g[y] & g[a]) - targets:
                for c in (g[z] & g[a] & g[b]) - targets:
                    found[a] = (a, b, c)
        if len(found) >= 3:
            print((x, y, z), *list(found.values())[:3])
            return
    raise AssertionError("undecided graph")


count = 0
for s in sys.stdin.buffer:
    check(s.strip())
    count += 1
print(count, "rejected")
