"""Reproduce the 029c experiment without modifying the solver tree."""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import bench


def build(root, prefix):
    bench.build(root, prefix)
    src = root / 'src'
    main = src / 'kbH.cpp'
    mini = src / 'mini.h'
    bench.replace(mini, '#include "clauses.hpp"', '#include "guidance.hpp"')
    bench.replace(mini, '#include "solver-hook.hpp"', '#include "guided-hook.hpp"')
    bench.replace(mini, 'if (coverConflict())', 'if (tooFew() || coverConflict())')
    line = '            if (reqEvery &&'
    bench.replace(mini, line, '            if (propagated) continue;\n' + line)
    bench.replace(mini, '            int x = pick();', '''            int x = preferred ? preferred : pick();
            followed += (preferred != 0);''')
    line = '        if (need > 0) {'
    bench.replace(main, line, '''        mini.lazyNeed = 0;
        if (miniLimit && need > 0) {
            mini.lazyNeed = need;
            need = 0;
        }
''' + line)
    # The fallback does not share the lazy cardinality test.
    line = '    if (mini.four) { fprintf(stderr, "-4 is not in the fallback solver'
    bench.replace(main, line, '''    if (mini.lazyNeed) { fprintf(stderr, "lazy cardinality needs Mini\\n"); exit(1); }
''' + line)
    line = '      fprintf(stderr,"OPEN '
    bench.replace(main, line, '''      fprintf(stderr,"GUIDED %llu %llu %llu", mini.forced, mini.followed, mini.lazyCuts);
      for (int j=0; j<3; ++j) fprintf(stderr," %llu %llu",mini.stageCalls[j],mini.stageCycles[j]);
      fprintf(stderr,"\\n");
''' + line)
    lib = prefix / 'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():
        lib /= 'x86_64-linux-gnu'
    subprocess.run(['g++', '-O3', '-march=native', '-std=c++17',
                    '-I', prefix/'include', '-I', bench.HERE, main,
                    lib/'libnautyL1.a', lib/'libcadical.a', '-o', root/'guided'], check=True)


def extras(graph):
    n = ord(graph[0])-63
    bits = [((ord(c)-63) >> i) & 1 for c in graph[1:] for i in reversed(range(6))]
    return sum(bits[:n*(n-1)//2]) - 3*11


def run(root, lib, cases, rev=False, baseline='before', bound=False):
    totals = [[0.0] + [0]*14 for _ in range(2)]
    wins = [0,0]
    for index,(tag, shape, cube, goal) in enumerate(cases):
        file = root/'shape.txt'
        file.write_text(shape + '\n')
        if goal:
            opt = (shape.split()[1] + ' -env -a -A -S -ri 50 -lo 1 -lt 1000 '
                   '-M 1000000000000 -pick 3').split()
            if bound:
                opt += ['-E', str(extras(goal))]
                tag = 'bound-' + tag
        else:
            opt = bench.OPTIONS + ['-l',lib,'-s','10']
        results = []
        cost = [0.0,0.0]
        for i in ((1,0) if (index+rev)%2 else (0,1)):
            version = (baseline,'guided')[i]
            start = bench.cpu()
            proc = subprocess.run([root/version, *opt, '-f',file], capture_output=True,
                                  env={'CUBE': cube, 'LC_ALL':'C', **({'ALLP':'1'} if goal else {})},
                                  text=True, cwd=root)
            cost[i] = bench.cpu()-start
            err = proc.stderr
            if proc.returncode:
                raise RuntimeError(err)
            assert ' hard=0 ' in err and ' structures=1 ' in err
            assert 'CUBE literals='+str(cube.count(',')+1)+'\n' in err
            conf = int(re.search(r' conf=(\d+) ', err)[1])
            rows = sorted(proc.stdout.splitlines())
            assert all(x.startswith('CAND ') for x in rows)
            assert f' candidates={len(rows)} ' in err
            if goal:
                assert 'CAND '+goal in rows
            results.append(rows)
            hook = [0]*3
            guide = [0]*9
            if version != 'before':
                hook = list(map(int,re.search(r'OPEN ([ \d]+)\n',err)[1].split()))
            if i:
                guide = list(map(int,re.search(r'GUIDED ([ \d]+)\n',err)[1].split()))
                assert sum(guide[3::2]) == hook[0] and sum(guide[4::2]) == hook[2]
            metrics = [conf,len(rows),*hook,*guide]
            assert len(metrics) == 14
            print(tag,version,f'{cost[i]:.4f}',*metrics,flush=True)
            for k,val in enumerate([cost[i],*metrics]):
                totals[i][k] += val
        assert results[0] == results[1]
        wins[int(cost[1] < cost[0])] += 1
    for v,summary in zip((baseline,'guided'),totals):
        print('total',v,*summary,flush=True)
    print('speedup',totals[0][0]/totals[1][0],'wins',wins[1],'of',sum(wins),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = ArgumentParser()
    parser.add_argument('--prefix', type=Path, default=os.getenv('KSPFX'))
    parser.add_argument('--library', type=Path)
    parser.add_argument('--category', choices=('controls','short','long','all'), default='controls')
    parser.add_argument('--reverse', action='store_true')
    parser.add_argument('--against-open', action='store_true', help='compare with 029 instead of stock')
    args = parser.parse_args()
    if not args.prefix:
        parser.error('supply --prefix or KSPFX with include/ and lib/')
    if args.category != 'controls':
        if not args.library:
            parser.error('supply --library for solver timings')
        args.library = args.library.resolve()
        assert sha256(args.library.read_bytes()).hexdigest() == (
            '80a0e17a20a55557992b11432f988cdf16eeaffe699cf915c74f18cfe5fb7c73')
    with TemporaryDirectory(prefix='ks-guided-') as name:
        work = Path(name)
        build(work,args.prefix.resolve())
        baseline = 'after' if args.against_open else 'before'
        for bound in (False,True):
            run(work,args.library,bench.controls(),args.reverse,baseline,bound)
        if args.category != 'controls':
            run(work,args.library,bench.trials(args.category),args.reverse,baseline)
