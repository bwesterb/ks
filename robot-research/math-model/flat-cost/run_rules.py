"""Compare real geometric rules on paired 29-ray trials."""
from argparse import ArgumentParser
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

import after
import probe

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'lower-extras'))
import bench


def build(root, prefix):
    src = root/'solver'
    shutil.copytree(bench.RUN/'solver',src)
    subprocess.run(['patch','-s','-p1','-i',bench.RUN/'split/cube.patch'],
                   cwd=src,check=True)
    lib = prefix/'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():
        lib /= 'x86_64-linux-gnu'
    main = src/'kbH.cpp'
    mini = src/'mini.h'
    bench.replace(main,'#include "mini.h"', '''static const int realRules =
    getenv("REAL_KS_RULES") ? atoi(getenv("REAL_KS_RULES")) : 0;
#include "mini.h"''')
    bench.replace(main,'    // CUBE=', '#include "ordinary.hpp"\n    // CUBE=')
    # setFour runs inside Mini. Leave the old structure precheck
    # untouched. With the new flag, reduce the residual budgets.
    needle = 'int s = T + deg[r] - 4 - (four == 6 && deg[r] <= 2);'
    bench.replace(mini, needle, needle + '''
            if ((realRules & 1) && four==6 && (n==29 || n==30))
                s=T+deg[r]-6;''')
    keys = ['g++','-O3','-march=native','-std=c++17','-I',prefix/'include',
            '-I',HERE,'-I',bench.HERE,main,lib/'libnautyL1.a',lib/'libcadical.a','-o']
    subprocess.run(keys+[root/'compare'],check=True)


def solve(program, lib, shape, cube, mode, cap=None):
    args = bench.OPTIONS + ['-l',lib,'-s','10','-f','/dev/stdin']
    if cap is not None:
        args[args.index('-M')+1] = str(cap)
    start = bench.cpu()
    proc = subprocess.run([program,*args], input=shape.rstrip()+'\n', capture_output=True,
                          env={'CUBE': cube,'LC_ALL':'C','REAL_KS_RULES':str(mode)},text=True)
    elapsed = bench.cpu()-start
    err = proc.stderr
    assert 'CUBE literals='+str(cube.count(',')+1)+'\n' in err
    if (cap is not None and proc.returncode == 1
            and err.endswith('-4 is not in the fallback solver; use a larger -M\n')):
        return elapsed, cap, 1
    if proc.returncode:
        raise RuntimeError(err)
    assert ' hard=0 ' in err and ' structures=1 ' in err
    conf = int(re.search(r' conf=(\d+) ',err)[1])
    rows = sorted(proc.stdout.splitlines())
    assert all(x.startswith('CAND ') for x in rows)
    assert f' candidates={len(rows)} ' in err
    assert not rows
    assert cap is None or 0 <= conf <= cap
    return elapsed,conf,0


def fixed(program, lib, rev):
    for i,(tag,shape,cube,_) in enumerate(bench.trials('all')):
        modes = (0,1,3) if tag.startswith('12-') else (0,3)
        for mode in (modes[::-1] if (i+rev)%2 else modes):
            sec,conf,censored = solve(program,lib,shape,cube,mode)
            assert not censored
            print(tag,mode,conf,round(sec,5),flush=True)


def sample(program, lib, idx, count=256, no_pair=False):
    depth = 5
    rng = random.Random(3100000+10*idx+depth)
    line = dict(probe.flat_list(29,12))[idx]
    if idx in (328,336):
        assert after.flat_number(line) == {328:33,336:41}[idx]
        methods = [0,1,5,13]
    else:
        methods = [0,1] if idx == 327 else [0,1,3]
    if no_pair:
        assert idx in (328,336)
        methods = [0,13,25]
    for i in range(count):
        weight,cube = probe.descend(29,line,depth,rng)
        j = i % len(methods)
        for mode in methods[j:]+methods[:j]:
            sec,conf,censored = solve(program,lib,line,cube,mode,65536)
            print(idx,depth,i,weight,mode,conf,censored,int(sec*1e6),flush=True)


def slow(program, lib, no_pair=False):
    line = (after.TIMES/'st'/'12.335').read_text()
    assert after.flat_number(line) == 41
    with (after.TIMES/'s1.1.probe.2.txt').open() as f:
        rows = [s.split() for s in f if s.startswith('12 1 335 ')]
    assert [s[7] for s in rows]==['4','6']
    for i,s in enumerate(rows):
        modes = [0,13,25] if no_pair else [0,1,5,13]
        for mode in modes[::-1] if i else modes:
            sec,conf,censored = solve(program,lib,line,s[-1],mode)
            assert not censored
            print(i,s[7],mode,conf,round(sec,5),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = ArgumentParser()
    parser.add_argument('--prefix',type=Path,required=True)
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--reverse',action='store_true')
    parser.add_argument('--no-pair',action='store_true',
                        help='compare 066j on the two slow lists')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--sample',type=int,nargs='+',
                       choices=[327,328,334,336,338,345,346])
    group.add_argument('--slow',action='store_true')
    args = parser.parse_args()
    if args.no_pair and not (args.slow or args.sample):
        parser.error('--no-pair needs --slow or --sample 328 336')
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        build(work,args.prefix.resolve())
        test, lib = work/'compare',args.library.resolve()
        if args.sample:
            for index in args.sample:
                sample(test,lib,index,no_pair=args.no_pair)
        elif args.slow:
            slow(test,lib,no_pair=args.no_pair)
        else:
            fixed(test,lib,args.reverse)
