"""107zq. Nine lists with three repeated rays and at most one isolated triple."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from three_repeats import diagrams, row, SOURCE


def cases():
    for bags in diagrams():
        if sum(n - 1 + c for n, c, _ in bags) != 3:
            continue
        paths = tuple(sorted([t for _, _, t in bags], key=lambda p: (-len(p), p)))
        if paths.count((3,)) <= 1:
            yield (), paths
    for t in product(range(1, 4), repeat=8):
        if sum(t) != 19 or t[3:].count(3) > 1:
            continue
        if t[:3] == tuple(sorted(t[:3])) and t[3:] == tuple(sorted(t[3:])):
            yield tuple((x,) for x in t[:3]), tuple((x,) for x in t[3:])


def jobs():
    jobs = sorted([row(*v) for v in cases()], reverse=True)
    assert len(set(jobs)) == len(jobs) == 35
    return jobs


def solver(path):
    s = (SOURCE/'vacancies.cpp').read_text()
    n = 't==9 && n>=13 && n<=18'
    assert s.count(n) == 1
    s = s.replace(n, 't==9 && n==19')
    hook = '        if(t==9)bound();'
    assert s.count(hook) == 1
    s = s.replace(hook, r'''        if(sizes=="112333333") {
            // Involutions on the lists respecting their singleton parts and
            // common rays. Carry the kth copy of each support to the kth
            // copy of the image support.
            array<int,9> p{0,1,2,3,4,5,6,7,8};
            do {
                bool ok=true;
                for(int i=0;i<t;i++) {
                    if(sizes[p[i]]!=sizes[i] || p[p[i]]!=i){ok=false;break;}
                }
                if(!ok)continue;
                vector<int>a,b;
                for(int i=0;i<n;i++) {
                    Mask u=support[i], v=0;
                    while(u){v|=bit(p[first(u)]);u&=u-1;}
                    if(v==support[i])continue;
                    int c=0;
                    for(int j=0;j<i;j++)if(support[j]==support[i])++c;
                    int j=0;
                    for(;j<n;j++)if(support[j]==v&&c--==0)break;
                    if(j==n){ok=false;break;}
                    if(j>i){a.push_back(i);b.push_back(j);}
                }
                if(ok&&!a.empty())exchange(a,b);
            } while(next_permutation(p.begin(),p.end()));
        }
'''+hook)
    path.write_text(s)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.solver:
        solver(args.solver)
        return
    if not args.check:
        for record in jobs():
            print(record)
        return
    stats = Counter()
    for record, line in zip(jobs(), args.check.read_text().splitlines(), strict=True):
        s, n, status, signs, intervals, count = line.split()
        assert (s, n, status) == (record.split()[0], '19', '20')
        for j, v in enumerate([1, count, signs, intervals]):
            stats[s, j] += int(v)
    for s in sorted({s for s,j in stats}, reverse=True):
        print(s, *(stats[s,j] for j in range(4)))


if __name__ == '__main__':
    main()
