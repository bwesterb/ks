"""107zb/c. Test four repeated rays on nine lists with a full centre."""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from full_stars import canonical
from six_obstruction import LISTS, MASKS

HERE = Path(__file__).resolve().parent


def shapes():
    for arm in [1, 2]:
        edges = [(0, 1), (0, 2), (0, 3)]
        edges.append((4, 5) if arm == 1 else (3, 4))
        paths = (2, 1, 1, 1) if arm == 1 else (1, 1, 1, 1)
        yield arm, paths, edges


def jobs():
    for arm, paths, edges in shapes():
        deg = Counter(v for pair in edges for v in pair)
        for tags in product(*(range(max(deg[i], 1), 4) for i in range(9))):
            if sum(tags) != 22 or not canonical(arm, paths, tags):
                continue
            order = sorted(range(9), key=tags.__getitem__)
            pos = [order.index(i) for i in range(9)]
            masks = [(1 << pos[x]) | (1 << pos[y]) for x, y in edges]
            masks += [1 << pos[i] for i in range(9) for _ in range(tags[i]-deg[i])]
            sizes = ''.join(str(tags[i]) for i in order)
            assert len(masks) == 18
            yield arm, paths, sizes, len(masks), sorted(masks)


def solver(target, unrestricted):
    source = (HERE.parent/'matching-cuts/vacancies.cpp').read_text()
    edge = '                edge[i][j]=edge[j][i]=++variables;'
    cut = '            if(!reason) return false;'
    assert source.count(edge) == source.count(cut) == 1
    skip = '                if(popcount(support[i])==2 && popcount(support[j])==2)continue;'
    if not unrestricted:
        source = source.replace(edge, skip+'\n'+edge)
    source = source.replace(cut, '''            if(!reason) {
                cerr<<"CAND "<<sizes;
                for(int j=0;j<n;j++) cerr<<" "<<support[j];
                for(int j=0;j<n;j++) cerr<<" "<<g[j];
                cerr<<endl;
                for(int k:selected) sat.add(-k);
                sat.add(0);
                continue;
            }''')
    target.write_text(source)


def forced_triangle(support, graph):
    """Two perpendicular pairs of opposite normals force a third."""
    for i, j, k, l in combinations(range(18), 4):
        axes = [graph[p] & graph[q] for p, q in
                [(i,j), (k,l), (i,k), (j,l), (i,l), (j,k)]]
        if not all(x.bit_count() == 1 for x in axes):
            continue
        x = [v.bit_length()-1 for v in axes]
        if len(set(x)) != 6:
            continue
        pairs = [(x[t], x[t+1]) for t in (0, 2, 4)]
        if sum(graph[a] >> b & 1 for a,b in pairs) < 2:
            continue
        for a,b in pairs:
            for c in range(18):
                if graph[a] & graph[b] & (1 << c):
                    if not support[a] & support[b] & support[c]:
                        return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='allow all extra pairs')
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--check', nargs=2, type=Path, metavar=('LOG', 'LEFT'))
    args = parser.parse_args()
    if args.solver:
        solver(args.solver, args.all)
        return
    data = sorted(jobs(), key=lambda z: (z[3], z[0], z[2], z[4]))
    assert len(data) == 102
    if not args.check:
        for _, _, s, n, masks in data:
            print(s, n, *masks)
        return
    log, left = args.check
    tally = Counter()
    for (arm, _, s, n, _), line in zip(data, log.read_text().splitlines(), strict=True):
        tag, size, state, signs, intervals, rows = line.split()
        assert (tag, int(size), state) == (s, n, '20')
        for j, count in enumerate([1, rows, signs, intervals]):
            tally[arm, j] += int(count)
    expected = [sum(1 << i for i, b in enumerate(LISTS) if x in b) for x in range(18)]
    header = 'CAND ' + ''.join(str(len(b)) for b in LISTS)
    diagrams = left.read_text().splitlines()
    diagrams.remove(' '.join(map(str, [header, *expected, *MASKS])))
    if args.all:
        for record in diagrams:
            head, sizes, *fields = record.split()
            assert head == 'CAND' and sizes == '222223333' and len(fields) == 36
            values = list(map(int, fields))
            assert values[:18] == data[44][-1]
            assert forced_triangle(values[:18], values[18:])
    else:
        assert not diagrams
    for arm in (1, 2):
        print(arm, *(tally[arm, j] for j in range(4)))
    print(len(diagrams), 'forced triangles, one candidate, 107za')


if __name__ == '__main__':
    main()
