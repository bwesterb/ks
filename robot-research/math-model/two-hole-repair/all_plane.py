"""107o. Flat systems in which a one-miss choice lies in the three planes."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys

from seven_cases import one, seven, zero

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "loose-thirteen"), str(HERE.parent / "flat-data")]
import shape
import check


def graphs29():
    # 094e decorated paths. Without a full basis use 094g as well.
    for paths, cycle in shape.shapes():
        n = 0
        edges = []
        for a, marks in paths:
            edges.extend((i, i+1) for i in range(n, n+a-1))
            end = n+a
            for x in (n, n+a-1)[:marks]:
                edges.extend(((x, end), (x, end+1)))
                end += 2
            n = end
        if cycle:
            edges.extend((n+i, n+(i+1) % cycle) for i in range(cycle))
        assert n + cycle == 13 and len(edges) == 10
        if not any(h for a, h in paths) and sum(a % 2 for a, h in paths) + cycle % 2 != 3:
            continue
        yield edges, True


def graphs30(t):
    for pieces in check.graphs(t, 3*t-30):
        edges = []
        n = 0
        for g in pieces:
            for j, row in enumerate(g):
                edges.extend((i+n, j+n) for i in range(j) if row >> i & 1)
            n += len(g)
        assert len(edges) == 3*t - 30 and n == t
        if t == 12 and any(len(set().union(*q)) == 10 for q in combinations(edges, 5)):
            continue
        simple = all(sum(a.bit_count() for a in b) <= 2*len(b) for b in pieces)
        yield edges, simple


def key(t, edges, matching, f):
    # The components are trees or unicyclic. Include the return point
    # of each simple walk when opening up a cycle in both directions.
    adj = [[] for _ in range(t)]
    for e in edges:
        a, b = e
        adj[a].append((b, e in matching))
        adj[b].append((a, e in matching))

    def encode(u, v, path):
        if u in path:
            return "z" + str(path.index(u)) + "."
        nodes = sorted(str(int(m)) + encode(w, u, path+(u,)) for w, m in adj[u] if w != v)
        return ("F" if u == f else "o") + "(" + "".join(nodes) + ")"

    components = []
    left = set(range(t))
    while left:
        cc = {min(left)}
        for _ in range(t):
            cc |= {v for u in cc for v, m in adj[u]}
        components.append(min(encode(u, -1, ()) for u in cc))
        left -= cc
    return tuple(sorted(components))


def systems(n, t):
    seen = set()
    for edges, simple in (graphs29() if n == 29 else graphs30(t)):
        degrees = Counter(x for e in edges for x in e)
        full = {x for x in degrees if degrees[x] == 3}
        for f in range(t):
            wings = {x for e in edges if f in e for x in e if x != f}
            q = len(wings)
            if full & wings:
                continue
            remaining = [e for e in edges if f not in e]
            required = {e for e in remaining if wings.intersection(e)}
            for s in range(7 if n == 29 else 8, min(t, n-17-q)):
                k = t-1-s
                if len(required) > k:
                    continue
                for matching in combinations(remaining, k):
                    covered = {x for e in matching for x in e}
                    if len(covered) != 2*k or required-set(matching) or (full-{f})-covered:
                        continue
                    if simple:
                        code = key(t, edges, matching, f)
                        if code in seen:
                            continue
                        seen.add(code)
                    yield s, wings, bool(full), f, edges, matching


def word(t, s, wings, full, f, edges, matching):
    shared = [e for e in edges if f not in e and e not in matching]
    groups = list(matching) + [(i,) for i in range(t) if i != f
                               and not any(i in e for e in matching)]
    assert len(groups) == s
    centre = {b: j for j, g in enumerate(groups) for b in g}
    # Assign octant edges near the previously assigned centres first.
    order = []
    for _ in range(s):
        def rate(j):
            near = [centre[x] for e in shared if j in map(centre.get, e)
                    for x in e if centre[x] != j]
            return sum(k in order for k in near), len(near), int(any(b in wings for b in groups[j]))
        order.append(max((j for j in range(s) if j not in order), key=rate))

    data = [s, len(wings), int(full), len(shared)]
    for j in order:
        e = groups[j]
        w = [i for i in e if i in wings]
        assert len(w) <= 1
        data.extend((len(e), len(w)))
        for i in e:
            if i in wings:
                continue
            entries = [k for k, edge in enumerate(shared) if i in edge]
            assert len(entries) <= 2
            data.extend((entries+[-1, -1])[:2])
    return data


def solver(n, t):
    if n == 30:
        return zero(t)
    line = "            if(!x && y>=n && y<n+6)continue;"
    source = one(True)
    assert source.count(line) == 1
    return source.replace(line, "")


def build(work, n, t):
    assert (n, t) in ((29, 13), (30, 12), (30, 13))
    work.mkdir(parents=True, exist_ok=True)
    with (work / "words").open("w") as file:
        for record in systems(n, t):
            print(*word(t, *record), file=file)
    subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-march=native",
                    f"-DNN={n}", f"-DNT={t}", HERE / "all_plane.cpp", "-o", work / "gen"],
                   check=True)
    seven.source = lambda: solver(n, t)
    seven.build(work, t)


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), *map(int, sys.argv[2:]))
