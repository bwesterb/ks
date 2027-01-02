"""107zr. Contacts at weight nineteen and the search above weight two."""
import argparse
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import subprocess as sp

ROOT = Path(__file__).resolve().parents[1]


def examples():
    # 073d, then 073e §1 in the solved labelling of nineteen.py.
    old = [(1,0,0), (0,1,0), (0,0,1), (0,1,1), (0,1,-1),
           (1,0,1), (1,0,-1), (1,1,0), (1,-1,0), (1,1,-1),
           (-1,1,1), (1,-1,1), (1,1,1)]
    graph = [0]*16
    for i, j in combinations(range(16), 2):
        if j < 13:
            edge = sum(a*b for a,b in zip(old[i], old[j])) == 0
        else:
            edge = i >= 13 or j == i+4
        if edge:
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    yield graph, [2]*3 + [1]*13
    saved = ROOT/'three-colours'/'nineteen.txt'
    data = saved.read_text().splitlines()[4].split()
    assert data[0] == '1'*19
    yield list(map(int, data[1:])), [1]*19


def extra(graph, w):
    n = len(graph)

    def six(start, used, weight):
        if weight == 6:
            yield used
            return
        for i in range(start, n):
            if not used & graph[i]:
                yield from six(i+1, used | 1 << i, weight+w[i])

    def masks(start, used, seen):
        yield used
        for i in range(start, n):
            if not graph[i] & (used | seen):
                yield from masks(i+1, used | 1 << i, seen | graph[i])

    choices = list(six(0, 0, 0))
    allowed = list(masks(0, 0, 0))
    least = min(sum(not (s & (i | j)) for s in choices)
                for i,j in combinations_with_replacement(allowed, 2))
    print(n, len(choices), len(allowed), least)
    assert least > 0


def source():
    s = (ROOT/'three-colours'/'nineteen.cpp').read_text()
    changes = [
        ('Q=1<<14', 'Q=1<<15'),
        ('stat[20]', 'stat[24]'),
        ('pick[10]', 'pick[11]'),
        ('fam[10][512]', 'fam[11][1024]'),
        ('len[10]', 'len[11]'),
        ('v.weight>6', 'v.weight>7'),
        ('if(!paired&&r+mass[s]<=2*q)return;',
         'if(q==r && 1+int(paired)+sizeS[s]>d)return;\n'
         '            if(!paired&&r+mass[s]<=2*q+1)return;'),
        ('r+p+mass[s]<=2*q||r+q+mass[pick[i-1]]<=2*p',
         'r+p+mass[s]<=2*q+1||r+q+mass[pick[i-1]]<=2*p+1'),
        ('need[i]=2*w[i]+1', 'need[i]=2*w[i]+2'),
        ('if(d-a>6', 'if(d-a>7'),
        ('n-1-i+2*r+1', 'n-1-i+2*r+2'),
        ('if(alpha[u]>6-r)', 'if(alpha[u]>7-r)'),
        ('d<=min(8,rem)', 'd<=min(9,rem)'),
        ('if(r==1){\n            for(int v=0;v<n;v++){',
         '{\n            for(int v=0;v<n;v++)if(w[v]==r){'),
        ('if(alpha[u]>5)return;', 'if(alpha[u]>7-minr)return;'),
        ('for(r=1;r<=5;r++)', 'for(r=minr;r<=maxr;r++)'),
        ('if(n>18-3*r||(r==1&&n<12))continue;', 'if(n>21-3*r)continue;'),
        ('weights(0,19-r);', 'weights(0,23-r);'),
        ('assert(3<=n&&n<=14);', 'assert(3<=n&&n<=15);'),
        ('i<=19;i++', 'i<=23;i++'),
        ('void run(){', 'int minr,maxr;\nvoid run(){'),
        ('int main(){','int main(int argc,char**argv){\n'
         '    assert(argc==3);minr=atoi(argv[1]);maxr=atoi(argv[2]);\n'
         '    assert(2<=minr&&minr<=maxr&&maxr<=5);')
    ]
    for a,b in changes:
        assert s.count(a) == 1, a
        s = s.replace(a,b)
    return s


def run(geng, solver):
    total = [0,0,0]
    for n in range(3, 13):
        with sp.Popen([geng, '-qfd2', str(n)], stdout=sp.PIPE) as gen:
            result = sp.run([solver, '3', '5'], stdin=gen.stdout,
                            capture_output=True, check=True)
            gen.stdout.close()
            assert gen.wait() == 0
        data = result.stderr.decode().splitlines()
        assert not result.stdout
        print(n, *data)
        assert data[0].startswith('inputs ')
        for row in data[1:]:
            _, full, signs, intervals = map(int, row.split())
            for j, count in enumerate([full, signs, intervals]):
                total[j] += count
    assert total == [4,0,0]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--run', nargs=2, metavar=('GENG', 'SOLVER'))
    args = parser.parse_args()
    if args.solver:
        args.solver.write_text(source())
    elif args.run:
        run(*args.run)
    else:
        for inputs in examples():
            extra(*inputs)
