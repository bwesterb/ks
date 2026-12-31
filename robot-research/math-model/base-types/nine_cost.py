"""Check 19 variables, two specified zeros, nine required geometric bases."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def insert_hooks(labels):
    code = (ROOT/'active-audit'/'classify.cpp').read_text()
    hooks = [
        ('constexpr int active_limit = 18;', 'constexpr int active_limit = 19;'),
        ('struct Cover {',
         '#include "pair_normals.hpp"\n#include "active_support.hpp"\nstruct Cover {'),
        ('if (!seen.insert(key(g,n)).second) return;',
         'if (!two_groups(g,n,k) || !seen.insert(key(g,n)).second) return;'),
        ('''if (std::all_of(g.begin(),g.begin()+n,[](Mask x){return x!=0;}))
            Cover(g,n,k,stats);''', '''int edges=0,isolated=0;
        for (int i=0; i<n; ++i) {
            edges+=size_of(g[i]);
            isolated+=g[i]==0;
        }
        int count=k+(edges/2-k)/3;
        if (count==9) {
            if (!isolated) Cover(g,n,k,stats);
            return;
        }
        if (isolated>3*(9-count)) return;'''),
        ('// One row for every', '#include "nine_cost.hpp"\n    // One row for every'),
        ('if (!transversals(0,0)) return;', 'initialise(); if (!transversals(0,0)) return;'),
        ('visit(all,Set{});', 'assign_groups(all);'),
        ('size_t least=edge_limit+1;',
         'size_t least=edge_limit+1; if (!limits(free,options,least)) return;'),
        ('Set rest=free;', 'Set rest=free & ~invalidate[e];'),
        ('if (!Bounds(g,n,k).survives()) return;',
         'if (!nine_survivor()) return;'),
        ('survivors+=stats.left;',
         'survivors+=stats.left;\n        std::cout << "interval tests " << unique_trials << std::endl;')
    ]
    if labels==3:
        # Keep all bare graphs at 18 variables. Partition just before visit().
        hooks = [(a,b) for a,b in hooks if 'two_groups(' not in b]
    for old,new in hooks:
        if code.count(old) != 1:
            raise RuntimeError(f'Check context search version at {old}')
        code = code.replace(old,new)
    return code


def enumerate_graphs(jobs,labels):
    assert labels in (2,3) and all(labels<=k<=6 for k in jobs)
    extra = ['-DKS_THREE_NORMALS'] if labels==3 else []
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'ctx'
        src = Path(t)/'special.cpp'
        src.write_text(insert_hooks(labels))
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_ENUM18',*extra,'-I',HERE,'-I',ROOT,
                        src,'-o',exe],check=True)
        for k in jobs:
            print('pair contexts',k,flush=True)
            result = subprocess.run([exe,str(21-labels),str(k),str(k)],check=True,text=True,
                                    stdout=subprocess.PIPE)
            print(result.stdout,end='',flush=True)
            assert 'SURVIVOR' not in result.stdout


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    jobs = list(map(int,sys.argv[1:])) or range(2,7)
    assert all(2<=k<=6 for k in jobs)
    enumerate_graphs(jobs,2)


if __name__ == '__main__':
    main()
