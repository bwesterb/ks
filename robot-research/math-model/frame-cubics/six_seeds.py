"""067k. Test closure under a missing cubic on graphs and optional solver trails."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'review'))
from matching import read_graph

DATA = HERE.parents[1]/'experiments/interval-test'
ROOT = Path(os.environ.get('KS_RESULTS', '~/ks-results')).expanduser()/'agents/ring5/SEARCH'


def bases(g):
    return [(x,y,z) for x,nb in enumerate(g) for y in sorted(nb) if x < y
            for z in sorted(nb & g[y]) if y < z]


def frames(g):
    return bases(g) + [(x,y) for x,nb in enumerate(g) for y in sorted(nb)
                       if x < y and not nb & g[y]]


def graphs(name):
    for line in (DATA/name).read_text().splitlines():
        g = read_graph(line)
        yield g, [set() for _ in g]


def pairs(words):
    return [tuple(map(int, word.split(':')[1].split('-'))) for word in words]


def samples():
    for path in sorted((ROOT/'b').glob('smp.*.*')):
        _, t, i = path.name.split('.')
        h, n, k, *triples = (ROOT/f'a/st/{t}.{i}').read_text().split()
        assert (h, n, k, len(triples)) == ('S','29',t,int(t))
        edges = [e for v in triples for e in combinations(map(int, v.split(',')),2)]
        for row,line in enumerate(path.read_text().splitlines(),1):
            if not line:
                continue
            plus, minus = line.split('|')
            g = [set() for _ in range(29)]
            no = [set() for _ in g]
            for a,b in edges + pairs(plus.split()[3:]):
                g[a].add(b)
                g[b].add(a)
            for a,b in pairs(minus.split()):
                no[a].add(b)
                no[b].add(a)
            assert len(bases(g)) == int(t)
            assert all(not a & b for a,b in zip(g,no))
            yield int(t), i, row, g, no


def record(g, no):
    f = frames(g)
    n = len(g)
    assert max(n,len(f)) < 64
    assert all(len(a & b) <= 1 for a,b in combinations(g,2))
    inc = [sum(1 << j for j,v in enumerate(f) if i in v) for i in range(n)]
    forbidden = [sum(1 << v for v in h) for h in no]
    return ' '.join(map(str, [n,len(f),len(bases(g)),*inc,*forbidden]))+'\n'

def verify(g, no, seed, cover):
    """Replay the positive certificate with sets and a separate model injection."""
    f = frames(g)
    n = len(g)
    chosen = {e for j,e in enumerate(f) if seed >> j & 1}
    assert 0 < len(chosen) <= 6
    while True:
        m = {x for x in range(n) if sum(x in e for e in chosen) >= 2}
        enlarged = chosen | {e for e in f if m.intersection(e)}
        if enlarged == chosen:
            break
        chosen = enlarged
    if cover:
        assert all(b in chosen for b in bases(g))
        return
    forbidden = [set(a) for a in no]
    for x,y in combinations(m,2):
        if y not in g[x] and (g[x] & g[y] or any(g[z] & g[y] for z in g[x])):
            forbidden[x].add(y)
            forbidden[y].add(x)
    assert any(len(g[x] & m) > 1 for x in m)
    assert all(forbidden[x] & m or any(len(g[y] & (m-{x})) > 1 for y in m-{x})
               for x in m)

    def test(target):
        if len(m) > len(target):
            return False
        order = sorted(m, key=lambda x:-len(g[x] & m))
        def extend(used):
            if len(used) == len(m):
                return True
            x = order[len(used)]
            for y in range(len(target)):
                if y in used:
                    continue
                if any((v in g[x] and w not in target[y]) or
                       (v in forbidden[x] and w in target[y]) for v,w in zip(order,used)):
                    continue
                if extend(used+[y]):
                    return True
            return False
        return extend([])

    # Petersen as an outer cycle and an inner star.
    p = [{(i-1)%5,(i+1)%5,i+5} for i in range(5)]
    p += [{(i-2)%5+5,(i+2)%5+5,i} for i in range(5)]
    assert not test(p)
    assert not test([{1,2,3},{0,2,4},{0,1,5},{0,6},{1,6},{2,6},{3,4,5}])

def check(exe, name, data, all_frames):
    text = ''.join(record(g,no) for g,no in data)
    result = subprocess.check_output([exe, str(int(all_frames))], input=text, text=True)
    counts = Counter()
    for (g,no),line in zip(data,result.splitlines(),strict=True):
        a,b = map(int,line.split())
        if a:
            verify(g,no,a,True)
        if b:
            verify(g,no,b,False)
        counts[len(bases(g)) if name.startswith('partial') else name, bool(a), bool(b)] += 1
        if name == 'real.g6':
            assert not (a or b)
    print(name, 'all' if all_frames else 'listed', sorted(counts.items()), flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument('--trails', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'six'
        subprocess.run([os.environ.get('CXX','g++'), '-std=c++20', '-O3',
                        '-march=native', HERE/'six_seeds.cpp','-o',exe],check=True)
        for name in ('real.g6','angle-passes.g6','eleven.g6'):
            data = list(graphs(name))
            check(exe,name,data,False)
            if name == 'eleven.g6':
                check(exe,name,data,True)
        if args.trails:
            data = [(g,no) for t,i,row,g,no in samples()]
            check(exe,'partial positive',[(g,[set() for _ in g]) for g,_ in data],True)
            check(exe,'partial both',data,True)


if __name__ == '__main__':
    main()
