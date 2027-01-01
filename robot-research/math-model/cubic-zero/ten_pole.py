"""091g. Through ten contexts on eighteen active rays, all active triples."""
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import pole_signs

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT/'active-rays'))
from verify import isomorphic


def domains(total):
    """Resize the 056bc support table. Bound only supports of size <= 8."""
    h = (ROOT/'base-types'/'active_support.hpp').read_text()
    h = h.replace('#include "../squared_intervals.hpp"','#include "squared_intervals.hpp"')
    h = h.replace('[24]', '[27]').replace('n<=24','n<=27')
    if total == 10:
        h = h.replace('512','1024').replace('511','1023')
        h = h.replace('t<9','t<10').replace('t==9','t==10')
    else:
        assert total == 9
    assert f'on[{1<<total}]' in h and f'assert(t=={total})' in h
    return h


def source():
    code = (ROOT/'active-audit'/'classify.cpp').read_text()

    def replace(a,b):
        nonlocal code
        if code.count(a) != 1:
            raise RuntimeError(f'Check version at {a}')
        code = code.replace(a,b)

    replace('struct Cover {','''#include "squared_intervals.hpp"
using std::countr_zero,std::countl_zero;
''' + pole_signs.source() + '''
#include "active_filters.hpp"

struct Cover {
    Filter filters;''')
    replace('''        if (std::all_of(g.begin(),g.begin()+n,[](Mask x){return x!=0;}))
            Cover(g,n,k,stats);''', '''        int isolated=0, edges=0;
        assert(n==18);
        for (int i=0; i<n; ++i) {
            isolated+=!g[i];
            edges+=size_of(g[i]);
        }
        int count=k+(edges/2-k)/3;
        if (count==TOTAL) {
            if (!isolated) Cover(g,n,k,stats);
            return;
        }
        if (isolated>3*(TOTAL-count)) return;''')
    replace('        if (!transversals(0,0)) return;',
            '        if (!filters.init(g,k,contexts,edge) || !transversals(0,0)) return;')
    replace('        symmetries();','        symmetries(); index_rows();')
    replace('if (!Bounds(g,n,k).survives()) return;',
            'if (!filters.good_triples(g) || !passes(g,k)) return;')
    i = code.index('    void visit(Set free,Set chosen)')
    j = code.index('        if (options.none())')
    code = code[:i]+'''    #include "watch.hpp"
    void visit(Set free,Set chosen,int depth=0,int last=-1) {
        ++stats.nodes;
        if (!acyclic()) return;
        Set options;
        size_t least=edge_limit+1;
        if (!filters.needs(free,options,least,g) ||
            !lex_rows(free,chosen,options,least) ||
            !unmet(free,chosen,options,least,depth,last)) return;
''' + code[j:]
    replace('            auto [x,y]=edge[e];', '''            auto [x,y]=edge[e];
            if (!filters.fits(g,x,y)) continue;''')
    replace('visit(rest,chosen|var[x][y]);','''filters.K[x]+=filters.r[y]; filters.K[y]+=filters.r[x];
            visit(rest,chosen|var[x][y],depth+1,e);
            filters.K[x]-=filters.r[y]; filters.K[y]-=filters.r[x];''')
    replace('survivors+=stats.left;', '''survivors+=stats.left;
        std::cout << "frames " <<triad<< " signs "<<signs<<" trials "<<unique_trials<< " shallow "<<shallow<<std::endl;''')
    return code


def augment(g,k):
    n = len(g)
    q = list(g)+[0]*(k+1)
    for i in range(k):
        for j in (2*i,2*i+1,n+k):
            q[n+i] |= 1<<j
            q[j] |= 1<<(n+i)
    return q


def target():
    g = [0]*18
    blocks = [(2*i,2*i+1) for i in range(5)]
    blocks += [(0,2,10),(1,4,11),(3,13,14),(5,10,12),(15,16,17)]
    blocks += [(1,6),(2,8),(3,15),(4,9),(5,16),(6,8),(7,12),(7,13),(9,14),(11,17)]
    for b in blocks:
        for i,j in combinations(b,2):
            g[i] |= 1<<j
            g[j] |= 1<<i
    return augment(g,5)


def verify(result,total,k):
    lines = result.splitlines()
    assert lines[0] == 'n bare nodes covers tests survivors'
    n,_,_,_,_,count = map(int,lines[-2].split())
    assert n == 18 and len(lines) == count+3
    assert (count>0) == ((total,k)==(10,5))
    for line in lines[1:-2]:
        tag,s,p,*g = line.split()
        assert tag == 'SURVIVOR' and int(s)==len(g)==18 and int(p)==k
        assert isomorphic(augment(list(map(int,g)),k),target())


def run(total,jobs):
    allowed = range(5,7 if total==9 else 9)
    assert total in (9,10) and all(k in allowed for k in jobs)
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        exe = d/'check'
        src = d/'check.cpp'
        src.write_text(source())
        (d/'domains.hpp').write_text(domains(total))
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                        '-std=c++20','-DKS_ENUM18',f'-DTOTAL={total}',
                        '-I',d,'-I',HERE,'-I',ROOT,'-I',ROOT/'base-types',
                        src,'-o',exe],check=True)
        for k in jobs:
            print('contexts',total,'pairs',k,flush=True)
            out = subprocess.check_output([exe,'18',str(k),str(k)],text=True)
            print(out,end='',flush=True)
            verify(out,total,k)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv)>1:
        t,*jobs = map(int,sys.argv[1:])
        assert jobs
        run(t,jobs)
    else:
        run(9,[5,6])
        run(10,[5,6,7,8])
