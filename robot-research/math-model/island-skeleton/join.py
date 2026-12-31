"""Join the two graphs of 064d. Python 3.10+, C++20, nauty geng."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
from subprocess import Popen, run, PIPE
from tempfile import TemporaryDirectory

from remainder import bits, consistent, decode, different, extends, signs, triangles

HERE = Path(__file__).resolve().parent
EXPECTED = {13: (5853,80,320), 14: (223,8,30)}


def partitions(g, labels):
    """First three labels are different. Partition the rest in order."""
    def extend(groups, i):
        if i == len(labels):
            yield groups
            return
        u = labels[i]
        for j,t in enumerate(groups):
            union = sum(labels[h.bit_length()-1] for h in bits(t))
            if not different(g, u, union):
                new = groups[:j]+[t | 1<<i]+groups[j+1:]
                yield from extend(new, i+1)
        yield from extend(groups+[1<<i], i+1)
    yield from extend([1,2,4], 3)


def failures(words, groups):
    """Words respecting the actual identifications, compressed to one bit per group."""
    for w in words:
        if all((t & w) in (0,t) for t in groups):
            yield sum(1<<j for j,t in enumerate(groups) if t & w)


def outside(m, geng, work):
    data = defaultdict(lambda: defaultdict(list))
    counts = Counter()
    with (work/'patterns').open('w') as out, Popen(
            [geng, '-cqfd2', str(m)], stdout=PIPE) as graphs, Popen(
            [work/'component'], stdin=graphs.stdout, stdout=PIPE) as stream:
        graphs.stdout.close()
        for line in stream.stdout:
            a,b = line.split(b' - ')
            name, *t = a.split()
            g = decode(name)
            assert len(g) == m
            labels = list(map(int,t))
            q = sum(p.bit_count() == 2 for p in labels)
            words = list(map(int,b.split()))
            assert words[0] == 0
            for groups in partitions(g, labels):
                h = len(groups)
                masks = list(failures(words,groups))
                if any(not any(w>>i & 1 for w in masks) for i in range(h)):
                    continue
                actual = [sum(labels[x.bit_length()-1] for x in bits(v)) for v in groups]
                if not signs(g, actual, True):
                    continue
                data[q,h][sum(1<<w for w in masks)].append((name,actual))
                counts[q,h] += 1
                print(q,h,len(masks),*masks,file=out)
        assert stream.wait() == graphs.wait() == 0
    print(m, 'partitions after signs', sorted(counts.items()), flush=True)
    return data


def decode_inside(line):
    q,n,k,s,a,u,*rows = map(int,line.split())
    assert len(rows) == n
    g = {1<<i: r for i,r in enumerate(rows)}
    # Rows of appended vertices list their neighbours in the covered part.
    for x,r in g.items():
        for y in bits(r):
            g[y] |= x
    assert a.bit_count() == 3 and not a & u and (a|u) & ~s == 0
    assert len(triangles(g)) == k
    return q,g,s,a,u


def with_frame(g, a):
    h = g.copy()
    f = 7<<len(g)
    for x,v in zip(bits(a),bits(f)):
        h[v] = x | (f^v)
        h[x] |= v
    return h


def rows_on(g, terminals):
    """Independent choices in R on the given order of terminals, including optional ones."""
    bases = triangles(g)
    for word in range(1<<len(terminals)):
        if word & 7 == 7:
            continue
        selected = sum(x for i,x in enumerate(terminals) if word>>i & 1)
        banned = sum(terminals)
        for x in bits(selected):
            assert not (g[x] & sum(terminals))
            banned |= g[x]
        if extends(g, [b for b in bases if not b & selected], banned):
            yield word


def complete(g, terminals, name, labels, order):
    """order[j] gives the label of the jth terminal."""
    shift = len(g)
    h = g | {x<<shift: r<<shift for x,r in decode(name).items()}
    for x,i in zip(terminals,order):
        t = labels[i]<<shift
        h[x] |= t
        for y in bits(t):
            h[y] |= x
    return h


def join(data, line, counts):
    q,g,s,a,u = decode_inside(line)
    counts['supports'] += 1
    if not consistent(with_frame(g,a),bits(s)):
        return
    counts['after signs'] += 1
    terminals = [*bits(a),*bits(u)]
    choices = data[q,len(terminals)]
    words = list(rows_on(g,terminals))
    found = False
    for axes in permutations(range(3)):
        for free in permutations(range(3,len(terminals))):
            order = axes+free
            mask = sum(1 << sum(1<<j for i,j in enumerate(order) if w>>i & 1)
                       for w in words)
            for record, items in choices.items():
                if mask & ~record:
                    continue
                found = True
                for name, labels in items:
                    h = complete(g,terminals,name,labels,order)
                    assert len(triangles(h)) == len(triangles(g))+q+1
                    assert not extends(h,triangles(h),0)
                    counts['joins'] += 1
                    assert not consistent(h,bits(s)), (s,h)
    assert found


def main():
    assert __debug__
    parser = ArgumentParser()
    parser.add_argument('--geng', default='geng')
    parser.add_argument('--compiler', default='g++')
    parser.add_argument('--cores', type=Path, help='optional output of low_degree_mates --list 17')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for src,target in [('component.cpp','component'),('inside.cpp','inside'),
                           ('../connectivity/low_degree_mates.cpp','covered')]:
            run([args.compiler,'-std=c++20','-O3',HERE/src,'-o',work/target],check=True)
        cores = args.cores or work/'cores'
        if not args.cores:
            with cores.open('wb') as out:
                run([work/'covered','--list','17'],stdout=out,check=True)
        for m in (14,13):
            data = outside(m,args.geng,work)
            counts = Counter()
            with cores.open('rb') as src, Popen(
                    [work/'inside',str(m),work/'patterns'],stdin=src,stdout=PIPE) as stream:
                for line in stream.stdout:
                    join(data,line,counts)
                assert stream.wait() == 0
            print(m, counts, flush=True)
            assert tuple(counts[x] for x in ('supports','after signs','joins')) == EXPECTED[m]


if __name__ == '__main__':
    main()
