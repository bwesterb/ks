"""030e. A KS ray has at least nineteen active companions in real dimension three."""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import eighteen
import seventeen
import sixteen

HERE = Path(__file__).resolve().parent
RUNS = [(0,4)] + [(k,k) for k in range(5,10)]
BARE = [1442629,1443992,1162954,452130,64050,1590]
KEPT = [867,11275,18406,3940,0,0]


def build(work):
    src = (HERE.parent/'active-audit'/'classify.cpp').read_text()
    before = '        ++stats.bare;'
    assert src.count(before)==1
    # Theorem 091g handles up to ten contexts, including coincident normals.
    src = src.replace(before, before+'''
        int twice=0;
        for(int i=0;i<n;++i)twice+=size_of(g[i]);
        assert(twice>=2*k && (twice-2*k)%6==0);
        if(k+(twice-2*k)/6<=10)return;''')
    before = '    std::cout << "n bare'
    assert src.count(before)==1
    src = src.replace(before,'''    std::cout.exceptions(std::ios::failbit | std::ios::badbit);
'''+before)
    src = src.replace('    if (argc==1) assert(survivors==1);',
                      '    std::cout.flush();')
    source = work/'more.cpp'
    source.write_text(src)
    exe = work/'more'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                    '-std=c++20','-DKS_ENUM18',source,'-o',exe],check=True)
    return exe


def classify(work,dest,parts):
    dest.mkdir(exist_ok=True,parents=True)
    exe = build(work)
    for i in parts:
        a,b = RUNS[i]
        path = dest/f'part{i}'
        print('pairs',a,b,flush=True)
        with path.open('w') as f:
            subprocess.run([exe,'18',str(a),str(b)],stdout=f,check=True)
        counts,graphs = seventeen.read([path],18)
        assert counts[0]==BARE[i] and len(graphs)==KEPT[i]


def contexts(g):
    k = len(g)-19
    mask = (1<<18)-1
    count = sum((g[i]&g[j]&mask).bit_count() for i in range(18)
                for j in range(i) if g[i]>>j&1)
    assert count%3==0
    return k+count//3


def residual(exe,graphs):
    unique = {}
    counts = Counter()
    for g in graphs:
        if contexts(g)>10:
            counts[len(g)-19]+=1
            unique.setdefault(seventeen.relabel(g,18),g)
    print('inputs',sorted(counts.items()),'grouped',len(unique),flush=True)
    assert counts=={2:1,3:52,4:814,5:11275,6:18406,7:3940}
    assert len(unique)==13191
    left = sixteen.survivors(exe,list(unique.values()),34)
    profile = Counter(len(g)-19 for g in left)
    print('after depth 34',len(left),sorted(profile.items()),flush=True)
    assert profile=={2:1,3:4,4:55,5:198,6:242,7:65}
    return left


def read(paths):
    for i,path in enumerate(paths):
        counts,graphs = seventeen.read([path],18)
        assert counts[0]==BARE[i]
        assert sum(contexts(g)>10 for g in graphs)==KEPT[i]
        yield from graphs


def horizontal(exe,old_paths,left):
    sys.path.insert(0,str(HERE.parent/'connectivity'))
    import five_horizontal as five
    old = five.fh.order17_graphs(exe,old_paths)
    five.fh.verify(exe,old,left)
    five.verify(exe,old,left)


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--generate',type=Path,help='write classifier logs in this directory and stop')
    source.add_argument('--logs',nargs=6,type=Path,help='complete classifier logs in pair-count order')
    parser.add_argument('--part',type=int,choices=range(6))
    parser.add_argument('--horizontal',nargs='+',type=Path,help='also run 051t with these order-17 logs')
    args = parser.parse_args()
    if args.part is not None and not args.generate:
        parser.error('--part needs --generate')
    if args.generate and args.horizontal:
        parser.error('--horizontal runs at verification time')
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        if args.generate:
            classify(work,args.generate,range(6) if args.part is None else [args.part])
            return
        paths = args.logs
        if not paths:
            classify(work,work,range(6))
            paths = [work/f'part{i}' for i in range(6)]
        exe = work/'filter'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        '-DKS_WIDE_INTERVALS',HERE/'filter.cpp','-o',exe],check=True)
        left = residual(exe,read(paths))
        eighteen.check(exe,left)
        if args.horizontal:
            horizontal(exe,args.horizontal,left)


if __name__ == '__main__':
    main()
