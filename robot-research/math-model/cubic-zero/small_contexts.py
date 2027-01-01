"""Ten contexts, at most four pairs. See 091c."""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import marked
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'active-extension'))
import seventeen
import sixteen


def generator():
    # Allow a nineteenth variable for the two-pair calculation.
    s = (ROOT/'active-audit'/'classify.cpp').read_text()
    for a,b in (
        ('active_limit = 18','active_limit = 19'),
        ('void visit(const Graph& g) {','void visit(const Graph& g,int t=0) {'),
        ('                visit(h);','                visit(h,t+1);'),
        ('        if (std::all_of(g.begin()', '        if (t+k>=9 && std::all_of(g.begin()'),
        ('        // Add any triangle','        if(t+k==10)return;\n        // Add any triangle')):
        assert s.count(a) == 1
        s = s.replace(a,b)
    return s


def signature(g,n):
    k = len(g)-n-1
    t = sum((g[i]&g[j]&((1<<n)-1)).bit_count()
            for i in range(n) for j in range(i) if g[i]>>j&1)
    assert t%3 == 0
    return k, k+t//3


def check(n,paths,exe):
    counts,graphs = seventeen.read(paths,n)
    def keep(g):
        k,t = signature(g,n)
        return k <= (2 if n == 19 else 4) and 9 <= t <= 10
    short = [g for g in graphs if keep(g)]
    by_size = Counter(signature(g,n) for g in short)
    print(n,'restricted inputs',sorted(by_size.items()))
    assert by_size == {17:{(4,9):177, (4,10):70},
                       18:{(3,9):7, (3,10):2, (4,9):2391, (4,10):880},
                       19:{}}[n]
    unique = {}
    for g in short:
        unique.setdefault(seventeen.relabel(g,n),g)
    left = sixteen.survivors(exe,list(unique.values()),34)
    print(n,'labelled',len(short),'grouped',len(unique),'after intervals',len(left),flush=True)
    assert len(unique) == {17:69,18:857,19:0}[n]
    if n == 19:
        assert counts == [35910,42974646,1830273,1148173,0], counts
    if n == 18:
        target = [0]*23
        for i,j in marked.graph()-{(16,21)}:
            sixteen.join(target,i,j)
        assert len(left) == 1 and seventeen.relabel(left[0],n)==seventeen.relabel(target,n)
    else:
        assert not left


def build(work,source,name):
    x = work/name
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',
                    '-DKS_ENUM18',source,'-o',x],check=True)
    return x


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    for n in (17,18,19):
        parser.add_argument('--logs'+str(n),nargs='+',type=Path,
                            help='existing complete classifier output files for this order')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        w = Path(td)
        src = w/'contexts.cpp'
        src.write_text(generator())
        classify = build(w,src,'contexts')
        exe = build(w,ROOT/'active-extension'/'filter.cpp','filter')
        for n in (17,18,19):
            paths = getattr(args,'logs'+str(n))
            if not paths:
                paths = [w/str(n)]
                with paths[0].open('w') as f:
                    subprocess.run([classify,str(n),'0','2' if n==19 else '4'],
                                   stdout=f,check=True)
            check(n,paths,exe)


if __name__ == '__main__':
    main()
