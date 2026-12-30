"""Reproduce the 029 comparison on recorded search nodes, with no SAT software."""
from argparse import ArgumentParser
from collections import Counter, namedtuple
from hashlib import sha256
from itertools import combinations
import lzma
from pathlib import Path
import re
from statistics import mean
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
Record = namedtuple('Record', 'T seed probe shape row d level open variables clauses '
                              'path fast cut interrupted used floor bound ns')


def reconstruct(archive):
    """Return the two benchmark files rebuilt from the 006 nodes.T.seed files."""
    output, probes = [], []
    for T in (12,13):
        for seed in (1,2):
            serial = 0
            src = archive / f'nodes.{T}.{seed}'
            for line in src.read_text('ascii').splitlines():
                if line.startswith('#'):
                    _, i, weight, cube, status, seconds, dumps = line.split()
                    assert re.fullmatch(r'[+-]\d+-\d+(?:,[+-]\d+-\d+)*',cube)
                    serial += 1
                    tag = f'{T} {seed} {serial} {int(i)+1}'
                    output.append(f'# {tag}\n')
                    if status == '0' and float(seconds) > 0.3:
                        probes.append(f'{tag} {cube}\n')
                else:
                    index, d, level, g, o = line.split()
                    assert index == i
                    output.append(f'{d} {level} {g} {o}\n')
    return ''.join(output).encode('ascii'), ''.join(probes).encode('ascii')


def validate(raw):
    """Check that the shape named in the header really occurs in the graph."""
    shapes = {}
    for T in (12,13):
        src = HERE.parent/f'flat-data/flat{T}.txt'
        for i, shape in enumerate(src.read_text().splitlines(),1):
            triples = [tuple(map(int,t.split(','))) for t in shape.split()]
            mul = Counter(v for t in triples for v in t)
            assert len(triples) == T and len(mul) == 29 and max(mul.values()) == 2
            edges = {tuple(sorted(e)) for t in triples for e in combinations(t,2)}
            assert len(edges) == 3*T
            shapes[T,i] = [j*(j-1)//2+i for i,j in edges]
    number = 0
    for line in raw.decode('ascii').splitlines():
        if line.startswith('#'):
            T, seed, probe, shape = map(int,line.split()[1:])
            indices = shapes[T,shape]
            number += 1
        else:
            d, level, g, o = line.split()
            assert len(g) == len(o) == 69 and ord(g[0]) == ord(o[0]) == 92
            assert all((ord(g[1+k//6])-63) >> (5-k%6) & 1 for k in indices)
    assert number == 160


def run(raw, degree):
    with TemporaryDirectory(prefix='ks-029-') as name:
        exe = Path(name)/'check'
        subprocess.run(['g++','-std=c++17','-O3','-march=native',
                        HERE/'check.cpp','-o',exe],check=True)
        args = [exe, '--recheck'] + (['--degree'] if degree else [])
        output = subprocess.run(args, input=raw, stdout=subprocess.PIPE,check=True)
    records = [Record(*map(int,s.split())) for s in output.stdout.splitlines()]
    assert len(records) == 7506 and len(set(r[:3] for r in records)) == 118
    return records


def report(rows):
    print('T d_range nodes path fast full unknown mean_fast_us')
    for T in (12,13):
        group = [r for r in rows if r.T == T]
        for lo,hi in [(0,8),(9,11),(12,14),(15,17),(18,20),(21,23),(0,23)]:
            s = [r for r in group if lo <= r.d <= hi]
            print(T, f'{lo}-{hi}', len(s),sum(r.path for r in s),
                  sum(r.fast for r in s),sum(r.cut for r in s),
                  sum(r.interrupted for r in s),f'{mean(r.ns for r in s)/1000:.2f}')
        keep = [r for r in group if not r.path and not r.cut]
        better = [r for r in keep if r.bound > max(r.d,r.floor)]
        print(T,'survivors',len(keep),'stronger',len(better),
              'highest',max(keep,key=lambda r:r.bound))
        print(T,'survivors by lower bound',
              sorted(Counter(r.bound for r in keep).items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    p = ArgumentParser()
    p.add_argument('--archive',type=Path,help='directory containing nodes.T.seed')
    p.add_argument('--degree', action='store_true',help='also require degree at least three')
    args = p.parse_args()
    raw = lzma.decompress((HERE/'sample.txt.xz').read_bytes())
    probes = (HERE/'probes.txt').read_bytes()
    assert sha256(raw).hexdigest() == '4ea57db0f2e2b21d24b3647c05a23ceaad2ddee7957cd157acbbd726ab8ba2ca'
    assert sha256(probes).hexdigest() == 'f72a15642ae1cae9aef10105210964a2569e97b7f983a5768fcdb201e7c099cf'
    if args.archive:
        assert reconstruct(args.archive) == (raw,probes)
    validate(raw)
    report(run(raw,args.degree))
