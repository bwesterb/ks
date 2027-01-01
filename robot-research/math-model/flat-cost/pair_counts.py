"""032e. Pair counts during the trials of 032. See the note for the archive."""
import argparse
from collections import Counter, defaultdict
from functools import cache
import csv
import lzma
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

import probe
HERE = Path(__file__).resolve().parent
for directory in ('lower-extras','local-freedom','loose-thirteen'):
    sys.path.insert(0,str(HERE.parent/directory))
import bench
import through_eleven as f
import tally

DATA = HERE/'pair_counts.xz'


def build(root,prefix):
    src = root/'solver'
    shutil.copytree(bench.RUN/'solver',src)
    sp.run(['patch','-s','-p1','-i',bench.RUN/'split/cube.patch'],cwd=src,check=True)
    lib=prefix/'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():lib/='x86_64-linux-gnu'
    m=src/'mini.h'
    main=src/'kbH.cpp'
    bench.replace(m,'    bool resolve() {',(HERE/'density.inc').read_text()+'\n    bool resolve() {')
    s=m.read_text()
    assert s.count('conflicts++;')==2 and s.count('decisions++;')==1
    m.write_text(s.replace('conflicts++;','observe(true); conflicts++;').replace('decisions++;','observe(false); decisions++;'))
    bench.replace(main,'        nConf += mini.conflicts;', '        mini.reportSizes();\n        nConf += mini.conflicts;')
    sp.run(['g++','-O3','-march=native','-std=c++17','-I',prefix/'include','-I',bench.HERE,main,lib/'libnautyL1.a',lib/'libcadical.a','-o',root/'density'],check=True)
    return root/'density'


def run(program,n,t,line,cube,cap):
    args=(probe.OPTIONS/('opt' if t<=13 else 'opt14')).read_text().split()
    args[0]=str(n)
    args[args.index('LIBRARY')]=str(probe.LIBRARY)
    args[args.index('-M')+1]=str(cap)
    r=sp.run([program,*args,'-f','/dev/stdin'],text=True,input=line,
             env={'LC_ALL':'C','CUBE':cube},capture_output=True)
    if r.returncode==1 and r.stderr.endswith('-4 is not in the fallback solver; use a larger -M\n'):
        c,h=cap,1
    else:
        if r.returncode or ' structures=1 ' not in r.stderr or ' hard=0 ' not in r.stderr:raise RuntimeError(r.stderr)
        c=int(re.search(r'^WORK conf=(\d+)',r.stderr,re.MULTILINE)[1])
        h=0
    sizes=[Counter()for _ in range(11)]
    for s in r.stderr.splitlines():
        if s.startswith('PIECE '):
            _,b,w=s.split()
            sizes[10][int(b)]+=int(w)
        if not s.startswith('SIZES '):continue
        _,u,*tokens=s.split()
        for a in tokens:
            k,x=map(int,a.split('='))
            sizes[int(u)][k]+=x
    assert sum(sizes[0].values())==sum(sizes[1].values())==c,(r.stderr,c)
    assert len({sum(z.values())for z in sizes[2:5]})==1
    assert sum(sizes[5].values())==sum(sizes[6].values())
    assert all(sum(x.values())==sizes[5][75] for x in sizes[7:])
    return c,h,sizes


def tasks():
    records=list(csv.DictReader((Path(probe.__file__).parent/'probe.csv').open()))
    j=0
    for n,t,i,d,w,line,cube,caps in probe.plan():
        for cap in caps:
            r=records[j]
            j+=1
            assert tuple(map(int,list(r.values())[:6]))==(n,t,i,d,w,cap)
            if n in [29,30] and t>=12:
                yield j,n,t,i,d,w,line,cube,cap,int(r['conflicts']),int(r['censored'])
    assert j==len(records)

def replay(prefix):
    base = Path.home()/'tmp'
    base.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as directory:
        program = build(Path(directory),prefix)
        for j,n,t,i,d,w,line,cube,cap,c,h in tasks():
            nc,nh,S = run(program,n,t,line,cube,cap)
            assert (nc,nh) == (c,h), (j,n,t,i,c,h,nc,nh)
            parts = [','.join(str(k)+'='+str(v) for k,v in sorted(s.items())) or '-' for s in S]
            yield ' '.join(map(str,(j,n,t,i,d,w,c,h,*parts))) + '\n'


@cache
def graph(z):
    H=[0]*11
    for i in reversed(range(11)):
        for j in reversed(range(i)):
            if z & 1:
                H[i] |= 1 << j
                H[j] |= 1 << i
            z >>= 1
    assert z == 0 and f.edges(H) == 17
    return f.canon(tuple(H))


def quant(a,p):
    left=sum(a.values())*p
    for k in sorted(a):
        left -= a[k]
        if left <= 0:
            return k


def summarize(raw,archive=False):
    if archive:
        keep={i for i,line in probe.flat_list(29,13)
              if tally.group(line) in ('remaining 000','remaining 001','remaining 011')}
    results = defaultdict(lambda:[Counter() for _ in range(11)])
    jobs = Counter()
    originals=list(csv.DictReader((HERE/'probe.csv').open()))
    indices = set()
    for line in raw:
        values = line.split()
        assert len(values)==19
        j,n,t,i,d,w,c,h=map(int,values[:8])
        assert j not in indices
        indices.add(j)
        ref = list(originals[j-1].values())
        assert tuple(map(int, ref[:5]+ref[6:8]))==(n,t,i,d,w,c,h)
        hist = [Counter() for _ in range(11)]
        for col,part in zip(hist,values[8:]):
            if part == '-':
                continue
            for field in part.split(','):
                k,v = map(int,field.split('='))
                col[k]+=v
        assert sum(hist[0].values())==sum(hist[1].values())==c
        assert len({sum(z.values()) for z in hist[2:5]})==1
        assert sum(hist[5].values())==sum(hist[6].values())
        assert all(sum(x.values())==hist[5][75] for x in hist[7:])
        tags = [str(n),f'{n}.{t}',f'{n}.cap{h}']
        if archive and (n,t)==(29,13) and i in keep:
            tags.append('29.13after094c')
        for tag in tags:
            jobs[tag] += 1
            for dst,src in zip(results[tag],hist):
                dst.update(src)
    assert len(indices) == 1664
    for tag in sorted(results):
        C,A,D,F,gap,piece,opened,size,extra,free,masks = results[tag]
        print(tag,jobs[tag],sum(D.values()),quant(D,.5),quant(D,.99),max(D),
              sum(C.values()),quant(C,.5),quant(C,.99),max(C),max(F),
              sum(piece.values()),piece[75])
        if '.' in tag:
            continue
        print(' size, gap 0, gap 1', [(j,piece[j],piece[64+j]) for j in range(10,19)])
        print(' open',opened,'open on eleven',free)
        print(' closure',sorted(size.items()))
        print(' further equations',sorted(extra.items()))
        groups=Counter()
        for z,count in masks.items():
            groups[graph(z)]+=count
        classes=Counter()
        for g,count in groups.items():
            classes[f.classify(g)]+=count
        print(' eleven-ray graphs',len(groups),'occurrences',classes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',type=Path,metavar='PREFIX')
    args=parser.parse_args()
    with lzma.open(DATA,'rt',encoding='ascii') as f:
        rows=f.readlines()
    if args.replay:
        for i,(before,after) in enumerate(zip(rows,replay(args.replay.resolve()),strict=True),1):
            assert before==after, i
    summarize(rows,args.replay is not None)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
