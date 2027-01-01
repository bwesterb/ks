"""091f. Test ten geometric bases on 18 active and three horizontal rays."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def build_source():
    source = (ROOT / 'active-audit' / 'classify.cpp').read_text()

    def replace(old,new):
        nonlocal source
        if source.count(old) != 1:
            raise RuntimeError(f'Check version at {old}')
        source = source.replace(old,new)

    # Reuse the path calculation, passing the graph as an argument.
    s = (ROOT / 'small-cuts' / 'three_separation.cpp').read_text()
    s = s[s.index('using Word'):s.index('uint64_t seen')]
    assert s.count('paths()') == 1
    s = s.replace('paths()','paths(const Mask* g, int n)')
    prefix = '''#include "squared_intervals.hpp"
using std::array, std::countr_zero, std::countl_zero;
'''
    replace('struct Cover {', prefix+s+'''
#include "three_labels.hpp"

struct Cover {
    Labels labels;''')

    # Retain ALL pair and triple contexts. Only the extra edges are thinned.
    replace('''        if (std::all_of(g.begin(),g.begin()+n,[](Mask x){return x!=0;}))
            Cover(g,n,k,stats);''', '''        int isolated=0, edges=0;
        assert(n==18);
        for (int i=0; i<n; ++i) {
            isolated+=!g[i];
            edges+=size_of(g[i]);
        }
        int count=k+(edges/2-k)/3;
        if (count==10) {
            if (!isolated) Cover(g,n,k,stats);
            return;
        }
        if (isolated>3*(10-count)) return;''')
    replace('        for (int i=0; i<k; ++i) if (!can_colour(0,0,i)) return;','')
    replace('        if (!transversals(0,0)) return;', '''        labels.set_up(g,k,edge);
        if (!labels.all.any() || !transversals(0,0)) return;''')
    replace('        symmetries();','        symmetries(); index_rows();')
    replace('visit(all,Set{});','visit(all,Set{},labels.all);')
    replace('    void test() {','    void test(Pool live) {')
    i = source.index('        if (!Bounds(')
    j = source.index('        for (int e=0; e<int(edge.size()); ++e) if (options[e])')
    source = source[:i]+'''        for (int l=0; l<labels.count; ++l) if (live[l]) {
            if (passes(g,k,labels.colour[l])) ++stats.left;
        }
    }

    #include "watch.hpp"
    void visit(Set free, Set chosen, Pool live, int depth=0, int last=-1) {
        ++stats.nodes;
        if (!acyclic()) return;
        Set options;
        size_t least=edge_limit+1;
        if (!labels.needs(free,options,least,g) ||
            !lex_rows(free,chosen,options,least) ||
            !unmet(free,chosen,options,least,depth,last)) return;
        if (options.none()) { test(live); return; }
''' + source[j:]
    replace('            auto [x,y]=edge[e];', '''            auto [x,y]=edge[e];
            Pool after=labels.with_edge(live,g,x,y);
            if (!after.any()) continue;''')
    replace('visit(rest,chosen|var[x][y]);','visit(rest,chosen|var[x][y],after,depth+1,e);')
    replace('survivors+=stats.left;', '''survivors+=stats.left;
        std::cout << "assignments " << trials << " signs " << signs << std::endl;''')
    return source


def run(jobs):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)/'check.cpp'
        source.write_text(build_source())
        for size in (6,7,8):
            todo = [k for k in jobs if max(6,k)==size]
            if not todo:
                continue
            exe = Path(work)/'check'
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                            '-std=c++20','-DKS_ENUM18',f'-DK_MAX={size}',
                            '-I',HERE,'-I',ROOT,'-I',ROOT/'base-types',
                            source,'-o',exe],check=True)
            for k in todo:
                print('pair contexts',k,flush=True)
                result = subprocess.run([exe,'18',str(k),str(k)],text=True,
                                        stdout=subprocess.PIPE,check=True)
                print(result.stdout,end='',flush=True)
                head,summary,counts = result.stdout.splitlines()
                assert head == 'n bare nodes covers tests survivors'
                assert summary.split()[-1] == '0'


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    jobs = list(map(int,sys.argv[1:])) or [5,6,7,8]
    assert all(5<=k<=8 for k in jobs)
    run(jobs)
