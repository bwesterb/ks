"""091p. Twenty active rays and two perpendicular neighbours of the pole."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import nineteen_pole
import pole_signs
import two_labels

ROOT = Path(__file__).resolve().parents[1]
# Bare graphs, nodes, covers, omission tests passed, interval calls.
EXPECTED = {
    2: (11524, 912930134, 11798638, 11751937, 241702),
    3: (4684, 3976842545, 93301175, 92500378, 1814321),
    4: (1248, 3724813901, 111426312, 109661088, 2885594),
    5: (297, 808703214, 22845276, 22434384, 476931),
    6: (74, 50185361, 1582962, 1572381, 27847),
    7: (18, 1537505, 41149, 41149, 608),
    8: (5, 36376, 127, 127, 0)
}


def source():
    s = two_labels.build_source()

    def replace(a,b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a,b)

    replace('active_limit = 19;', 'active_limit = 20;')
    s = s.replace('[19]', '[20]')
    replace('++stats.bare;', '++stats.bare; if(stats.bare<FROM || stats.bare>TO)return;')
    replace('stats.bare%200', 'stats.bare%50')

    # Use the grouping tests of 091d, then the active tests of 091g.
    h = (ROOT/'base-types'/'pair_normals.hpp').read_text()
    h = h[:h.index('struct TrialKey')]
    h += '\nusing std::countr_zero,std::countl_zero;\n'+pole_signs.source()+'\nuint64_t unique_trials=0;\n'
    t = (ROOT/'cubic-zero'/'active_filters.hpp').read_text()
    t = t[t.index('struct Filter'):t.index('// Group by a full')]
    t = t.replace('[18]', '[20]').replace('i<18;', 'i<20;')
    t = t.replace('T==TOTAL && k>=5 && k<=8', '(T==9||T==10)&&k>=2&&k<=8')
    replace('#include "pair_normals.hpp"\nstruct Cover {',
            h+'\n#include "support.hpp"\n'+t+'\nstruct Cover {\n    Filter filters;')
    replace('        if (!transversals(0,0)) return;',
            '        if(!filters.init(g,k,contexts,edge) || !transversals(0,0)) return;')
    replace('        if(constraints(all))partitions(all);', '        index_rows();partitions(all);')

    # No graph cache. The counts labelled "unique" are calls after signs.
    replace('static cosine::Test test;\n        static TrialKey keys;', 'static support::Test test;')
    i = s.index('        q[pole]=bit(pole);')
    s = s[:i]+s[s.index('        for (int j=n; j<pole;',i):]
    i = s.index('        if(keys.seen')
    s = s[:i]+'''        if(!paths<24>(q,pole+1,n))return false;
        ++unique_trials;
        return !test.refuted(pole+1,q,4);
    }
'''+s[s.index('    // One row for every',i):]

    replace('    void visit(Set free,Set chosen) {','''    #include "watch.hpp"
    void visit(Set free,Set chosen,int depth=0,int last=-1) {''')
    replace('if (!acyclic() || !ordered(free,chosen)) return;', 'if(!acyclic())return;')
    i = s.index('        Set unique, options;')
    s = s[:i]+'''        Set options; size_t least=edge_limit+1;
        if(!filters.needs(free,options,least,g) ||
           !lex_rows(free,chosen,options,least) ||
           !unmet(free,chosen,options,least,depth,last))return;
'''+s[s.index('        if (options.none())',i):]
    replace('            auto [x,y]=edge[e];\n            // Forbid',
            '            auto [x,y]=edge[e];\n            if(!filters.fits(g,x,y))continue;\n            // Forbid')
    replace('            visit(rest,chosen|var[x][y]);','''            filters.K[x]+=filters.r[y];filters.K[y]+=filters.r[x];
            visit(rest,chosen|var[x][y],depth+1,e);
            filters.K[x]-=filters.r[y];filters.K[y]-=filters.r[x];''')
    return s


def verify(k,result):
    header,line,calls = result.splitlines()
    assert header == 'n bare nodes covers tests survivors'
    assert line.split()[0] == '20' and line.split()[-1] == '0'
    assert calls.startswith('unique ')
    assert (*map(int,line.split()[1:-1]),int(calls.split()[1])) == EXPECTED[k]


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts',nargs='*',type=int)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        w = Path(td)
        (w/'support.hpp').write_text(nineteen_pole.domains())
        src = w/'check.cpp'
        src.write_text(source())
        exe = w/'check'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',
                        '-DKS_ENUM18','-DFROM=1','-DTO=1000000','-I',ROOT/'base-types',
                        '-I',ROOT,src,'-o',exe],check=True)
        for k in args.counts or range(2,9):
            assert k in EXPECTED
            result = subprocess.check_output([exe,'20',str(k),str(k)],text=True)
            print(k,result,flush=True)
            verify(k,result)


if __name__ == '__main__':
    main()
