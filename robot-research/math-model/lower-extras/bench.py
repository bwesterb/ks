"""Reproduce the 029 controlled solver comparison in a fresh directory."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RUN = HERE.parents[1] / 'experiments/order28-run'
OPTIONS = ('29 -T -Q 20 -G -ri 50 -lo 1 -lt 1000 -M 1000000000000 -4 6 '
           '-ring 30,12 -pick 3 -mc 3,12 -QT -V 1 -RB 1 '
           '-req 3,5,99 -reqf 1,1,300,0,7,16').split()


def replace(file, needle, replacement):
    text = file.read_text()
    assert text.count(needle) == 1
    file.write_text(text.replace(needle, replacement))


def build(root, prefix):
    source = root / 'src'
    shutil.copytree(RUN / 'solver', source)
    mini = source / 'mini.h'
    main = source / 'kbH.cpp'
    for f, digest in (
        (mini, '5812b466dab539eb1d43604d73cdf6292ca95b40839966e9c279d37a4b340821'),
        (main, 'd67c57401787e87fe1499bf2f2448139e1448ac8118c4f32021e5dfe0e5fc5dd')):
        assert sha256(f.read_bytes()).hexdigest() == digest
    subprocess.run(['patch', '-p1', '-i', RUN/'split/cube.patch'], cwd=source, check=True)
    lib = prefix / 'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():
        lib /= 'x86_64-linux-gnu'
    keys = ['g++', '-O3', '-march=native', '-std=c++17',
            '-I', prefix/'include', '-I', HERE, main,
            lib/'libnautyL1.a', lib/'libcadical.a', '-o']
    subprocess.run(keys + [root/'before'], check=True)
    mini.write_text('#include "clauses.hpp"\n' + mini.read_text())
    line = '    // 10 full assignment,'
    replace(mini, line, '#include "solver-hook.hpp"\n' + line)
    line = '            if (reqEvery &&'
    replace(mini, line, """            if (coverConflict()) {
                if (!resolve()) return 20;
                if (conflicts >= maxConf) return 0;
                if (conflicts >= nextRestart) { nextRestart = conflicts + restartInt; cancel(0); }
                continue;
            }
""" + line)
    line = '      fprintf(stderr,"PROF wall='
    replace(main, line, '      fprintf(stderr,"OPEN %llu %llu %llu\\n", '
            'mini.coverCalls, mini.coverCuts, mini.coverCycles);\n' + line)
    subprocess.run(keys + [root/'after'], check=True)


def controls():
    """Leave every fourth absent pair and two thirds of actual extras undecided."""
    src = RUN.parent/'interval-test/eleven.g6'
    for idx, graph in enumerate(src.read_text().splitlines()):
        n = ord(graph[0])-63
        assert n in (29, 30)
        bits = [((ord(c)-63) >> i) & 1 for c in graph[1:] for i in reversed(range(6))]
        pairs = [(i,j) for j in range(n) for i in range(j)]
        current = {e for e,b in zip(pairs,bits) if b}
        if min(sum(i in e for e in current) for i in range(n)) < 3:
            continue
        triples = [t for t in combinations(range(n),3)
                   if set(combinations(t,2)) <= current]
        base = {e for t in triples for e in combinations(t,2)}
        assert len(triples) == 11
        cube = []
        for j,(x,y) in enumerate(pairs):
            e = x,y
            if e not in current and (j+idx)%4 != 0:
                cube.append(f'-{x}-{y}')
            elif e in current-base and (j+idx)%3 == 0:
                cube.append(f'+{x}-{y}')
        structure = ' '.join(','.join(map(str,t)) for t in triples)
        yield f'control-{idx+1}', f'S {n} 11 {structure}', ','.join(cube), graph


def trials(category):
    for line in (HERE/'probes.txt').read_text().splitlines():
        bases, seed, probe, index, cube = line.split()
        group = 'long' if bases == '13' and seed == '2' and probe in {'5','9','10','15'} else 'short'
        if category not in ('all', group):
            continue
        shape = (HERE.parent/f'flat-data/flat{bases}.txt').read_text().splitlines()[int(index)-1]
        yield f'{bases}-{seed}-{probe}-{index}', f'S 29 {bases} {shape}', cube, None


def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def run(root, lib, cases, rev):
    totals = [[0.0,0,0,0] for _ in range(2)]
    for index,(tag, shape, cube, goal) in enumerate(cases):
        file = root/'shape.txt'
        file.write_text(shape + '\n')
        if goal:
            opt = (shape.split()[1] + ' -env -a -A -S -ri 50 -lo 1 -lt 1000 '
                   '-M 1000000000000 -pick 3').split()
        else:
            opt = OPTIONS + ['-l',lib,'-s','10']
        results = []
        for i in ((1,0) if (index+rev)%2 else (0,1)):
            version = ('before','after')[i]
            start = cpu()
            proc = subprocess.run([root/version, *opt, '-f',file], capture_output=True,
                                  env={'CUBE': cube, 'LC_ALL':'C', **({'ALLP':'1'} if goal else {})},
                                  text=True, cwd=root)
            elapsed = cpu()-start
            err = proc.stderr
            if proc.returncode:
                raise RuntimeError(err)
            assert ' hard=0 ' in err and ' structures=1 ' in err
            assert 'CUBE literals='+str(cube.count(',')+1)+'\n' in err
            conf = int(re.search(r' conf=(\d+) ', err)[1])
            calls, cuts = map(int,re.search(r'OPEN (\d+) (\d+) ', err).groups()) if i else (0,0)
            rows = sorted(proc.stdout.splitlines())
            assert all(x.startswith('CAND ') for x in rows)
            assert f' candidates={len(rows)} ' in err
            if goal:
                assert 'CAND '+goal in rows
            results.append(rows)
            print(tag,version,f'{elapsed:.4f}',conf,calls,cuts,len(rows),flush=True)
            for k,val in enumerate((elapsed,conf,calls,cuts)):
                totals[i][k] += val
        assert results[0] == results[1]
    for v,summary in zip(('before','after'),totals):
        print('total',v,*summary,flush=True)
    assert totals[1][2] and totals[1][3]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    p = ArgumentParser()
    p.add_argument('--prefix', type=Path, default=os.getenv('KSPFX'))
    p.add_argument('--library', type=Path)
    p.add_argument('--category', choices=('controls','short','long','all'), default='controls')
    p.add_argument('--reverse', action='store_true')
    args = p.parse_args()
    if not args.prefix:
        p.error('supply --prefix or KSPFX with include/ and lib/')
    if args.category != 'controls':
        if not args.library:
            p.error('supply --library for solver timings')
        args.library = args.library.resolve()
        assert sha256(args.library.read_bytes()).hexdigest() == (
            '80a0e17a20a55557992b11432f988cdf16eeaffe699cf915c74f18cfe5fb7c73')
    with TemporaryDirectory(prefix='ks-extra-') as name:
        work = Path(name)
        build(work,args.prefix.resolve())
        run(work,args.library,controls(),args.reverse)
        if args.category != 'controls':
            run(work,args.library,trials(args.category),args.reverse)
