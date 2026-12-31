"""Nine geometric bases on 22 covered rays with a prescribed external one."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import nine_cost
from three_cost import eighteen, contexts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def k04(paths):
    counts,graphs=eighteen.seventeen.read(paths,18)
    assert counts==[1442629,1842132509,208880102,69499037,18813]
    cases=[g for g in graphs if contexts(g,18)==9]
    unique={}
    for g in cases:
        unique.setdefault(eighteen.seventeen.relabel(g,18),g)
    print('order 18 through four pairs',len(cases),len(unique),flush=True)
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++17',ROOT/'active-extension'/'filter.cpp',
                        '-o',exe],check=True)
        left=eighteen.sixteen.survivors(exe,list(unique.values()),34)
        print('after depth 34',len(left),flush=True)
        assert not left


def include_source(t,labels):
    source=nine_cost.insert_hooks(min(labels,3))
    assert source.count('constexpr int active_limit = 19;')==1
    source=source.replace('constexpr int active_limit = 19;',
                          'constexpr int active_limit = 20;')
    key=(HERE/'pair_normals.hpp').read_text().replace('22','23')
    header=(HERE/'nine_cost.hpp').read_text().replace('[19]','[20]')
    for old,new in [
        ('    void grouped_visit(const Set& all,int shared) {',
         (HERE/'group_bound.hpp').read_text()+
         '    void grouped_visit(const Set& all,int shared) {\n        bound_groups(shared);'),
        ('int f=upper>=f2[k]', 'upper=std::min(upper,cross_bound);\n        int f=upper>=f2[k]'),
    ]:
        assert header.count(old)==1
        header=header.replace(old,new)
    if labels==4:
        # Keep the capacity of three pairs per group. Increase only
        # the count of groups in the partition recursion.
        for old,new in [
            ('int labels=3;', 'int labels=4;'),
            ('count+k-i<3', 'count+k-i<labels'),
            ('j<3 && j<=count', 'j<labels && j<=count'),
            ('sizes[3]{}, required[3]{}','sizes[labels]{}, required[labels]{}'),
            ('Mask used[3]{}','Mask used[labels]{}'),
        ]:
            assert header.count(old)==1
            header=header.replace(old,new)
    (t/'pair_normals.hpp').write_text(key)
    (t/'nine_cost.hpp').write_text(header)
    (t/'ctx.cpp').write_text(source)


def run(labels,jobs):
    assert labels in (2,3,4) and all(labels<=k<=6 for k in jobs)
    extra=['-DKS_THREE_NORMALS'] if labels>=3 else []
    with tempfile.TemporaryDirectory() as work:
        t=Path(work)
        include_source(t,labels)
        exe=t/'ctx'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_ENUM18',*extra,'-I',HERE,'-I',ROOT,
                        t/'ctx.cpp','-o',exe],check=True)
        for k in jobs:
            print('labels',labels,'pair contexts',k,flush=True)
            result=subprocess.run([exe,str(22-labels),str(k),str(k)],check=True,
                                  text=True,stdout=subprocess.PIPE)
            print(result.stdout,end='',flush=True)
            assert 'SURVIVOR' not in result.stdout


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv)>1 and sys.argv[1]=='--k04':
        k04(sys.argv[2:])
    elif len(sys.argv)>1:
        labels,*jobs=map(int,sys.argv[1:])
        run(labels,jobs or (range(5,7) if labels==4 else range(labels,5)))
    else:
        for labels in (2,3):
            run(labels,range(labels,5))
