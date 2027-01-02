"""107zs. A degree-two vertex in weight twenty-two on nineteen rays."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from weight23 import examples

ROOT = Path(__file__).resolve().parents[1]


def compatibility():
    graph, _ = next(examples())

    def fives(start, used):
        if used.bit_count() == 5:
            yield used
            return
        for i in range(start, 16):
            if not used & graph[i]:
                yield from fives(i+1, used | 1 << i)

    def masks(start, used, seen):
        yield used
        for i in range(start, 16):
            if not seen & graph[i]:
                yield from masks(i+1, used | 1 << i, seen | graph[i])

    choices = list(fives(0, 0))
    allowed = list(masks(0, 0, 0))
    least = min(sum(not (u & s) and bool(s & (1 << x)) for s in choices)
                for x in range(16) for u in allowed if not u & (1 << x))
    print(len(choices), len(allowed), least)
    assert least > 0


def source():
    s = (ROOT/'three-colours'/'nineteen.cpp').read_text()
    changes = [
        ('alpha[u]>5', 'alpha[u]>4'),
        ('tau[v]=c/2;', 'tau[v]=c/2;if(tau[v]>2)return;'),
        ('tau[i]==w[i]', 'tau[i]==2'),
        ('for(int q=max(minWeight,internal+p);q<=r;q++)',
         'if(internal+p<=2)for(int q=minWeight;q<=r;q++)'),
        ('int j=max(1,tau[i]);', 'int j=1;'),
        ('N=n+1+d;', 'N=n+1+d;if(N<17||N>18)continue;'),
        ('for(r=1;r<=5;r++)', 'for(r=2;r<=2;r++)'),
        ('    ++s.full;', ''),
        ('    if(!Linear().reduce(g,N))return;', '''    int excess=0;
    for(int v=0;v<N;v++){
        int c=0;
        for(Mask u=g[v];u;u&=u-1)c+=bool(g[v]&g[first(u)]);
        assert(c<=4);
        excess+=c==4&&w[v]==1;
    }
    if(excess>N-16)return;
    ++s.full;
    if(!Linear().reduce(g,N))return;'''),
    ]
    for a,b in changes:
        assert s.count(a) == 1, a
        s = s.replace(a,b)
    return s


def has_eight(graph, weights):
    def rec(left, total):
        if total >= 8:
            return True
        while left:
            j = (left & -left).bit_length()-1
            left ^= 1 << j
            if rec(left & ~graph[j], total+weights[j]):
                return True
        return False

    return rec((1 << len(graph))-1, 0)


def restore(path):
    counts = [0,0,0]
    tried = 0
    for line in path.read_text().splitlines():
        row = line.split()
        assert row[0] == '1'*17+'2' and len(row) == 19
        graph = list(map(int,row[1:]))
        tau = [sum(bool(a & graph[j]) for j in range(18) if a & (1 << j))//2
               for a in graph]
        excess = {j for j in range(17) if tau[j] == 2}
        counts[len(excess)] += 1
        for y,z in combinations(range(17), 2):
            if excess - {y,z}:
                continue
            if graph[y] & graph[z] or graph[y] & (1 << z):
                continue
            old = graph + [(1 << y) | (1 << z)]
            old[y] |= 1 << 18
            old[z] |= 1 << 18
            w = [1]*19
            w[17] = w[y] = w[z] = 2
            tried += 1
            assert has_eight(old, w)
    print(counts, tried)
    assert counts == [0,9,32] and tried == 45


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--restore', type=Path)
    args = parser.parse_args()
    if args.solver:
        args.solver.write_text(source())
    elif args.restore:
        restore(args.restore)
    else:
        compatibility()
