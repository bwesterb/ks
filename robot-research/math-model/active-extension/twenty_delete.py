"""Deletion at twenty active rays with at most eleven bases away from X."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import tempfile

import ten_at_equality as ten
from ten_at_equality import sixteen, seventeen, nineteen_active as ext
import eighteen
import marked
from eleven_active import insert_active


class Final(ext.Trial):
    def possible_pairs(self, depth):
        # The recorded contexts already account for eleven bases.
        return self.known


def old_cases(work, paths):
    # Recover the 19-vertex cases of 030g before testing X at zero.
    exe, initial = ten.four.residual(work, paths[0])
    data = list(initial)

    def collect(graphs, check):
        assert check == exe
        data.extend(graphs)

    previous = ten.extend
    try:
        ten.extend = collect
        for k, path in enumerate(paths[1:], 5):
            _, n = ten.check(work, exe, path, k, 10, ten.COUNTS[k])
            assert n == {5: 11, 6: 3, 7: 0, 8: 0}[k]
    finally:
        ten.extend = previous
    assert len(data) == 23
    return exe, [None] + data


def extensions(g, exe):
    if g is None:
        # The unique 18-vertex case. Keep just the defining pair
        # and pole at the fourth formal normal, as in 030f.
        g = [0]*23
        for i, j in marked.graph() - {(16, 21)}:
            sixteen.join(g, i, j)
        h = insert_active(g, 18, 2)
        yield '2-pair', eighteen.pair(h, (18, 19))
        for i in range(18):
            yield '2-tri', eighteen.clique(h, (i, 18, 19))
        return

    old = seventeen.Extension(g, exe, 19)
    assert len(old.triples) + len(old.known) == 10
    h = insert_active(g, 19, 1)
    for i in range(19):
        if i not in old.matched:
            yield '1-pair', eighteen.pair(h, (i, 19))
    for i, j in combinations(range(19), 2):
        if not g[i] & g[j]:
            k = eighteen.clique(h, (i, j, 19))
            if ext.valid(k, g, 19):
                yield '1-tri', k


def check(work, paths):
    exe, data = old_cases(work, paths)
    ext.A = 20
    ext.ACTIVE = range(20)
    ext.MASK = (1 << 20) - 1
    counts = Counter()
    for i, old in enumerate(data):
        cases = list(extensions(old, exe))
        counts.update(tag for tag, _ in cases)
        keep = set(map(tuple, sixteen.survivors(exe, [g for tag, g in cases], 1)))
        for tag, g in cases:
            if tuple(g) not in keep:
                continue
            counts[tag + '-valid'] += 1
            trial = Final(g, exe, ten.NoPriorRestrictions())
            assert len(trial.triples) + len(trial.known) == 11
            if not trial.run('base'):
                raise RuntimeError(f'unresolved from case {i}, {tag}, {g}')
            counts['closed'] += 1
            counts['nodes'] += trial.nodes
        print(i, dict(counts), flush=True)
    assert counts['closed'] == 623


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs', nargs=5, type=Path, help='030g logs for k = 4 through 8')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        w = Path(td)
        if not args.logs:
            ten.generate(w)
        check(w, args.logs or [w/f'k{k}' for k in range(4, 9)])
