"""091k. Ten bases with three horizontal normals and nineteen active rays.

The generated Filter::init code replaces the pair-necessity test under
the original comment with the weaker private-occurrence test. The total
is always ten. The auxiliary Filter::needs replaces Labels::needs.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import ten_pole
import three_labels

HERE = ten_pole.HERE
ROOT = HERE.parent


def body():
    filters = (HERE / 'active_filters.hpp').read_text()
    filters = filters[:filters.index('// Group by a full adjacency')]
    # Retain ALL pair requirements. At T=10 infer necessity only
    # for contexts with a private occurrence.
    filters = filters.replace('18','19')
    filters = filters.replace('T==9||size_of(t)==2||','')
    filters = filters.replace('k>=5','k>=3')
    labels = (HERE / 'three_labels.hpp').read_text()
    labels = labels.replace('18','19').replace('5 <= k','3 <= k')
    labels = labels.replace('22','23').replace('21','22')
    labels = labels.replace('static cosine::Test test;','''static support::Test test;
    if (test.refuted(23,g,8)) return false;
    ++shallow;''').replace('!test.refuted(23,g,12)','!cosine::Test().refuted(23,g,34)')
    labels = labels.replace('uint64_t trials=0, signs=0;', 'uint64_t trials=0, signs=0, shallow=0;')
    return filters + labels


def source(progress=False):
    code = three_labels.build_source()

    def replace(a,b):
        nonlocal code
        if code.count(a) != 1:
            raise RuntimeError(f'Check version at {a}')
        code = code.replace(a,b)

    replace('active_limit = 18','active_limit = 19')
    replace('assert(n==18)','assert(n==19)')
    replace('if (c||i==j)', 'if (c||i==j||(i==n-1&&j<19)||(j==n-1&&i<19))')
    replace('#include "three_labels.hpp"','#include "body.hpp"')
    replace('Labels labels;', 'Labels labels; Filter filters;')
    replace('labels.set_up(g,k,edge);','''if(!filters.init(g,k,contexts,edge))return;
        labels.set_up(g,k,edge);''')
    replace('labels.needs(free,options,least,g)', 'filters.needs(free,options,least,g)')
    replace('Pool after=labels.with_edge(live,g,x,y);','''if (!filters.fits(g,x,y)) continue;
            Pool after=labels.with_edge(live,g,x,y);''')
    replace('visit(rest,chosen|var[x][y],after,depth+1,e);','''filters.K[x]+=filters.r[y]; filters.K[y]+=filters.r[x];
            visit(rest,chosen|var[x][y],after,depth+1,e);
            filters.K[x]-=filters.r[y]; filters.K[y]-=filters.r[x];''')
    replace('++stats.tests;', '++stats.tests; if(!filters.good_triples(g))return;')
    replace('if (passes(g,k,labels.colour[l])) ++stats.left;', '''if (passes(g,k,labels.colour[l])){
                ++stats.left;
                std::cout << "SURVIVOR " << n << " " << k;
                for(int i=0;i<n;++i)std::cout << " " << g[i];
                for(int i=0;i<k;++i)std::cout << " " << labels.colour[l][2*i];
                std::cout << std::endl;
            }''')
    replace('<< signs << std::endl;', '<< signs << " shallow " << shallow << std::endl;')
    if progress:
        status = 'std::cerr<<stats.bare<<" "<<stats.nodes<<" "<<stats.covers<<" "<<stats.tests<<" "<<trials<<" "<<signs<<" "<<stats.left<<" t="<<clock()/1e6<<std::endl;'
        replace('++stats.bare;', '++stats.bare; if(stats.bare%10==0)'+status)
        replace('++stats.nodes;', '++stats.nodes; if(stats.nodes%50000000==0)'+status)
    return code


def build(d,size,progress=False):
    exe = d/'check'
    src = d/'check.cpp'
    src.write_text(source(progress))
    (d/'body.hpp').write_text(body())
    (d/'domains.hpp').write_text(ten_pole.domains(10))
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                    '-std=c++20','-DKS_ENUM18','-DTOTAL=10',f'-DK_MAX={size}',
                    '-I',d,'-I',HERE,'-I',ROOT,'-I',ROOT/'base-types',
                    src,'-o',exe],check=True)
    return exe


def run(jobs):
    allowed = range(5,9)
    assert all(k in allowed for k in jobs)
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        for size in (6,7,8):
            todo = [k for k in jobs if max(6,k)==size]
            if not todo:
                continue
            exe = build(d,size,True)
            for k in todo:
                print('pair contexts',k,flush=True)
                out = subprocess.check_output([exe,'19',str(k),str(k)],text=True)
                print(out,end='',flush=True)
                head,summary,counts = out.splitlines()
                assert head == 'n bare nodes covers tests survivors'
                assert summary.split()[-1] == '0'
                assert counts.split()[-2:] == ['shallow','0']


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run(list(map(int,sys.argv[1:])) or [5,6,7,8])
