"""032f. Check stored trials or replay the survey and the matched search."""
import argparse
from collections import defaultdict
import lzma
from pathlib import Path
import random
import re
import shutil
import subprocess as sp
import tempfile

import pair_counts as pairs
from pair_counts import bench, probe, tally

HERE = Path(__file__).resolve().parent


def build(root,prefix,survey):
    src = root/'solver'
    shutil.copytree(bench.RUN/'solver',src)
    sp.run(['patch','-s','-p1','-i',bench.RUN/'split/cube.patch'],cwd=src,check=True)
    lib = prefix/'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():
        lib /= 'x86_64-linux-gnu'
    # Expand the determinant sign checker from 25 to 32 slots.
    signs = (HERE.parent/'large-stars/real_path_signs.hpp').read_text()
    for a,b in [('25]','32]'), ('320','512'), ('t64_t,5','t64_t,8'), ('int z=4','int z=7')]:
        assert a in signs
        signs = signs.replace(a,b)
    (root/'line.hpp').write_text(signs)
    m = src/'mini.h'
    main = src/'kbH.cpp'
    m.write_text('#include "chain.hpp"\n'+m.read_text())
    bench.replace(m,'    bool resolve() {',(HERE/'chain.inc').read_text()+'\n    bool resolve() {')
    if survey:
        bench.replace(m,'            decisions++;','            observeChain(); decisions++;')
    else:
        needle = 'int s = T + deg[r] - 4 - (four == 6 && deg[r] <= 2);'
        bench.replace(m, needle, needle + '''
            if (four==6 && (n==29 || n==30))
                s=T+deg[r]-6;''')
        bench.replace(m,'            if (!x) return 10;', '''            if (!x) return 10;
            if (cutChain()) {
                if (pc.empty() || !addBlocking(pc)) { ok = false; return 20; }
                if (conflicts >= maxConf) return 0;
                continue;
            }''')
    bench.replace(main,'        nConf += mini.conflicts;',
                  '        mini.printChain();\n        nConf += mini.conflicts;')
    flags = ['-DCHAIN_SURVEY'] if survey else []
    sp.run(['g++','-O3','-march=native','-std=c++20',*flags,
            '-I',prefix/'include','-I',bench.HERE,'-I',root,'-I',HERE,
            main,lib/'libnautyL1.a',lib/'libcadical.a','-o',root/'run'],check=True)
    return root/'run'


def run(program,n,t,line,cube,cap,mode):
    args = (probe.OPTIONS/('opt' if t<=13 else 'opt14')).read_text().split()
    args[0] = str(n)
    args[args.index('LIBRARY')] = str(probe.LIBRARY)
    args[args.index('-M')+1] = str(cap)
    start = bench.cpu()
    r = sp.run([program,*args,'-f','/dev/stdin'],text=True,input=line,
               env={'LC_ALL':'C','CUBE':cube,'CHAIN':str(mode)},capture_output=True)
    elapsed = round(1e6*(bench.cpu()-start))
    if r.returncode==1 and r.stderr.endswith('-4 is not in the fallback solver; use a larger -M\n'):
        c,h = cap,1
    else:
        if r.returncode or ' structures=1 ' not in r.stderr or ' hard=0 ' not in r.stderr:
            raise RuntimeError(r.stderr)
        c = int(re.search(r'^WORK conf=(\d+)',r.stderr,re.MULTILINE)[1])
        h = 0
    q = re.findall(r'^CHECK (.*)$',r.stderr,re.MULTILINE)
    assert len(q)==1, r.stderr
    return c,h,list(map(int,q[0].split())),len(r.stdout.splitlines()),elapsed


def survey(program):
    for j,n,t,i,d,w,line,cube,cap,c,h in pairs.tasks():
        nc,nh,S,_,_ = run(program,n,t,line,cube,cap,0)
        assert (nc,nh) == (c,h), (j,n,t,i,c,h,nc,nh)
        yield (j,n,t,i,d,w,c,h,*S)


def experiment(program,n,selected=None):
    cases = probe.flat_list(n,13)
    if n==29:
        cases = [(i,line) for i,line in cases if tally.group(line) in ('remaining 000','remaining 001')]
    assert len(cases)=={29:78,30:218}[n]
    rng = random.Random(105032000+n)
    rounds,depth = (4,6) if n==29 else (2,7)
    modes = [0,1,3]
    for rep in range(rounds):
        for j,(i,line) in enumerate(cases):
            w,cube = probe.descend(n,line,depth,rng)
            if selected is not None and (rep,n,i) not in selected:
                continue
            pos = (rep+j)%len(modes)
            for mode in modes[pos:]+modes[:pos]:
                cap = 65536 if selected is None else 1048576
                c,h,stats,z,micros = run(program,n,13,line,cube,cap,mode)
                yield (rep,n,13,i,depth,mode,c,h,micros,*stats,z,w)


def fresh(prefix,which):
    base = Path.home()/'tmp'
    base.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as directory:
        program = build(Path(directory),prefix,which=='survey')
        if which=='survey':
            yield from survey(program)
        else:
            for n in (29,30):
                rows = list(experiment(program,n))
                yield from rows
                selected = {(r[0],n,r[3]) for r in rows if r[7]}
                yield from experiment(program,n,selected)


def load(which):
    with lzma.open(HERE/f'chain_{which}.xz','rt') as stream:
        return [tuple(map(int,row.split())) for row in stream]


def summarize(rows,which):
    if which=='survey':
        with lzma.open(pairs.DATA,'rt') as f:
            old = [row.split() for row in f]
        for z,r in zip(rows,old,strict=True):
            assert z[:8] == tuple(map(int,r[:8]))
            assert z[8] == (0 if r[10]=='-' else sum(int(p.split('=')[1]) for p in r[10].split(',')))
            assert len(z)==33 and z[18]==z[15]+z[16]-z[17]
            assert z[23]<=z[22]<=z[13] and z[24]+z[25]<=z[22]
            assert list(z[26:])==sorted(z[26:]) and z[-1]<=z[25]
        for tag in [None,(29,12),(29,13),(29,14),(30,12),(30,13),(30,14)]:
            data = [z[8:] for z in rows if tag is None or z[1:3]==tag]
            print('survey',tag,len(data),*map(sum,zip(*data)))
        return
    by = defaultdict(dict)
    for z in rows:
        rep,n,t,i,d,r,c,h,us,q,x,y,w,out,prob = z
        assert t==13 and d==(6 if n==29 else 7) and r in (0,1,3)
        assert out==0 and us>=0 and 0<=x<=q and h in (0,1)
        if not r:
            assert q==x==y==w==0
        key = rep,n,i
        by[key].setdefault(r,[]).append(z)
    for n in (29,30):
        cases = [v for k,v in by.items() if k[1]==n]
        assert len(cases)=={29:312,30:436}[n]
        for v in cases:
            assert v.keys()=={0,1,3}
            assert len({z[-1] for l in v.values() for z in l})==1
            again = any(l[0][7] for l in v.values())
            for l in v.values():
                assert len(l)==1+again
                assert not l[-1][7]
                if not l[0][7]:
                    assert l[0][:8]+l[0][9:]==l[-1][:8]+l[-1][9:]
                else:
                    assert l[0][6]==65536<=l[-1][6]
        for k in (0,-1):
            for r in (0,1,3):
                data = [v[r][k][6:14] for v in cases]
                print('search',n,'initial' if k==0 else 'complete',r,len(data),*map(sum,zip(*data)))
        for r in (1,3):
            lower = sum(v[r][-1][6]<v[0][-1][6] for v in cases)
            equal = sum(v[r][-1][6]==v[0][-1][6] for v in cases)
            weighted = [sum(v[j][-1][6]*v[j][-1][-1] for v in cases) for j in (r,0)]
            print('changes',n,r,lower,equal,len(cases)-lower-equal,weighted[0]/weighted[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',type=Path,metavar='PREFIX')
    parser.add_argument('--only',choices=['survey','search'])
    parser.add_argument('--output',type=Path,help='write new plain rows for a single replay')
    args = parser.parse_args()
    if args.output and not (args.replay and args.only):
        parser.error('--output requires --only and --replay')
    for which in ([args.only] if args.only else ['survey','search']):
        if args.replay:
            rows = list(fresh(args.replay.resolve(),which))
            if args.output:
                with args.output.open('x') as out:
                    for z in rows:
                        print(*z,file=out)
            else:
                for a,b in zip(rows,load(which),strict=True):
                    if which=='survey':
                        assert a==b
                    else:
                        assert a[:8]+a[9:]==b[:8]+b[9:], (a,b)
        else:
            rows = load(which)
        summarize(rows,which)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions')
    main()
