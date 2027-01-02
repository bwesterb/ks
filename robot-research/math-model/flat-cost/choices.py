"""032g. Matched trials, or exhaust the 15 no-contact shapes with no 5+2."""
import argparse
from collections import defaultdict
from itertools import combinations
import lzma
from pathlib import Path
import random
import re
import subprocess as sp
import tempfile

import chain_search as c
from chain_search import bench, probe, tally

HERE = Path(__file__).resolve().parent
LIMIT = 16384


def build(root, prefix, amend=None):
    c.build(root, prefix, False)
    main = root/'solver/kbH.cpp'
    m = root/'solver/mini.h'
    line = '    // Symmetry breaking: lex-leader for generators of Aut(structure).'
    bench.replace(main, line, (HERE/'choices.inc').read_text() + '\n' + line)
    # When fixing the entire induced graph on the ordinary rays, take
    # only automorphisms preserving the additional contacts.
    line = '        EMPTYGRAPH(g, 1, tot);'
    bench.replace(main, line, line+'''
        for(int i=0;i<n;i++)for(mask r=oo[i];r;r&=r-1)if(i<__builtin_ctz(r))
            ADDONEEDGE(g,i,__builtin_ctz(r),1);''')
    line='    int pick() {'
    bench.replace(m,line,'''    std::vector<int> priors;
        int first() {
            int x=0;
            for(int p:priors) if((fr[p>>6]>>(p&63))&1) if(!x || act[x]<act[p])x=p;
            return x;
        }
        bool hardorder=false;
        int pick() {
            if(hardorder)if(int x=first())return x;''')
    line='        const int nw = (nv >> 6) + 1;                 // first unassigned variable'
    bench.replace(m,line,'''        if(!hardorder && !priors.empty())if(int x=first())return x;
    '''+line)
    line='        mini.nextRestart = mini.restartInt;'
    bench.replace(main,line,'''        {
                mini.priors.clear();
                int split=getenv("SPLIT")?atoi(getenv("SPLIT")):0;
                mini.hardorder=split>0;
                for(int i=1;i<=nvars;i++){
                    auto [x,y]=vp[i];
                    int orig=s.deg[x]+s.deg[y];
                    int p=abs(split);
                    if(p==orig)mini.priors.push_back(i);
                }
            }
    '''+line)
    if amend is not None:
        amend(main)
    flags = ['-O3', '-march=native', '-std=c++20', '-I', prefix/'include',
             '-I', bench.HERE, '-I', root, '-I', HERE]
    lib = prefix/'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():
        lib /= 'x86_64-linux-gnu'
    sp.run(['g++', *flags, main, lib/'libnautyL1.a', lib/'libcadical.a',
            '-o', root/'choices'], check=True)
    return root/'choices'


def shapes():
    source = HERE.parent/'flat-data/flat13.txt'
    for i, line in enumerate(source.read_text().splitlines(), 1):
        if tally.group(line) not in ('remaining 000', 'remaining 001'):
            continue
        homes = [set() for _ in range(29)]
        for j, b in enumerate(line.split()):
            for x in map(int, b.split(',')):
                homes[x].add(j)
        pairs = [p for p in homes if len(p)==2]
        if max(sum(j in p for p in pairs) for j in range(13)) > 2:
            continue
        six = any(len(set.union(*m))==12 for m in combinations(pairs, 6))
        yield i, six, 'S 29 13 '+line+'\n'


def trials(which):
    rng = random.Random(310131)
    jobs = []
    cases = list(shapes())
    assert len(cases)==29 and sum(six for i, six, _ in cases)==14
    for j in range(10):
        for i, six, line in cases:
            weight, path = probe.descend(29, line, 6, rng)
            if which=='order' or not six:
                jobs.append((i, j, weight, line, path))
    rng.shuffle(jobs)
    for t, (i, j, w, line, path) in enumerate(jobs):
        if which=='order':
            modes = [(-2,0),(3,0),(3,4),(3,3),(3,2),(3,-4),(2,0),(1,0),(-1,0)]
        else:
            modes = [(3,m) for m in (0,2,4,8,14,-1)]
            modes += [(s,m) for s in (2,-1) for m in (0,14,-1)]
        rng.shuffle(modes)
        for level, flag in modes:
            yield (t,i,j,w,level,flag), line, path


def run(program, line, env, cap, whole=False):
    if whole:
        args = ('29 -T -ri 50 -lo 1 -lt 1000 -M 8192 -4 6 -ring 30,12 -pick 3 '
                '-mc 3,12 -req 3,5,99 -reqf 1,1,300,0,7,16 -s 10').split()
    else:
        args = (probe.OPTIONS/'opt').read_text().split()
        args[0] = '29'
        args[args.index('LIBRARY')] = str(probe.LIBRARY)
    args[args.index('-M')+1] = str(cap)
    start = bench.cpu()
    p = sp.run([program,*args,'-f','/dev/stdin'], text=True, input=line,
               env={'LC_ALL':'C','CHAIN':'1',**env}, capture_output=True)
    elapsed = round(1e6*(bench.cpu()-start))
    if p.returncode==1 and p.stderr.endswith('-4 is not in the fallback solver; use a larger -M\n'):
        return cap, 1, elapsed, -1
    if p.returncode or ' structures=1 ' not in p.stderr or ' hard=0 ' not in p.stderr:
        raise RuntimeError(p.stderr)
    conf = int(re.search(r'^WORK conf=(\d+)', p.stderr, re.MULTILINE)[1])
    assert len(p.stdout.splitlines())==int(re.search(r' candidates=(\d+) hard=', p.stderr)[1])
    return conf, 0, elapsed, len(p.stdout.splitlines())


def exhaust(program):
    count = total = 0
    for i, six, line in shapes():
        if six:
            continue
        conf, cap, us, n = run(program, line, {'LEVEL':'-1', 'C7':'14'}, 8000000, True)
        print(i, conf, cap, n, flush=True)
        if cap or n:
            raise RuntimeError('unresolved')
        count += 1
        total += conf
    assert count==15
    print('closed', count, 'conflicts', total)


def check(which, program=None):
    rows = defaultdict(list)
    with lzma.open(HERE/f'choices_{which}.xz', 'rt') as stream:
        for record, (params, line, cube) in zip(stream, trials(which), strict=True):
            *key, conf, cap, us, n = map(int, record.split())
            assert tuple(key)==params
            t, i, j, weight, level, flag = params
            assert cap in (0,1) and n==-cap and us>=0 and 0<=conf<=LIMIT
            assert not cap or conf==LIMIT
            if program:
                opt = 'SPLIT' if which=='order' else 'C7'
                env = {'LEVEL':str(level), 'CUBE':cube, opt:str(flag)}
                z = run(program, line, env, LIMIT)
                if z[:2]!=(conf,cap) or z[3]!=n:
                    raise RuntimeError((params,z,(conf,cap,us,n)))
            rows[level,flag].append((conf, cap, us, weight*conf, weight*us))
    sums = {k: list(map(sum,zip(*v))) for k,v in rows.items()}
    for k in sorted(rows):
        conf, cap, us, wc, wu = sums[k]
        print(which, *k, len(rows[k]), conf, cap, f'{us/1e6:.3f}',
              f'{wc/sums[3,0][3]:.4f}', f'{wu/sums[3,0][4]:.4f}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prefix', type=Path, help='nauty and CaDiCaL installation, for replay')
    parser.add_argument('--whole', action='store_true', help='exhaust all 15, with no library')
    args = parser.parse_args()
    if args.whole and not args.prefix:
        parser.error('--whole requires --prefix')
    if args.prefix:
        work = Path.home()/'tmp'
        work.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=work) as root:
            program = build(Path(root), args.prefix.resolve())
            if args.whole:
                exhaust(program)
            else:
                for which in ('order','seven'):
                    check(which, program)
    else:
        for which in ('order','seven'):
            check(which)
