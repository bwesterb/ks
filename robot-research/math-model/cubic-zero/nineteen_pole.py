"""091i. Ten contexts, nineteen active rays and three pair requirements."""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile

import pole_signs
import small_contexts

ROOT = Path(__file__).resolve().parents[1]


def domains():
    h = (ROOT/'base-types'/'active_support.hpp').read_text()
    h = h.replace('"../squared_intervals.hpp"','"squared_intervals.hpp"')
    h = h.replace('[512]','[1024]').replace('assert(t<9);','assert(t<10);')
    h = h.replace('assert(t==9);','assert(t==9||t==10);\n        int size=1<<t;')
    h = h.replace('511','(size-1)').replace('<512','<size').replace('+512','+1024')
    assert h.count('int size=1<<t;')==1 and h.count('size-1')>=2
    return h


def source():
    s = small_contexts.generator()
    def rep(a,b):
        nonlocal s
        assert s.count(a)==1, a
        s=s.replace(a,b)
    rep('if(t+k==10)return;',
        'if(t+k==10||std::count(g.begin(),g.begin()+n,0)>3*(10-t-k))return;')
    rep('struct Cover {','''using std::countr_zero,std::countl_zero;
'''+pole_signs.source()+'''
uint64_t signs=0;
#include "support.hpp"
bool passes(const Graph& g, int n, int k){
    int last=n+k;
    assert(last<24);
    Mask h[24]{};
    std::copy_n(g.begin(),n,h);
    for(int i=0;i<k;++i){
        h[2*i]|=bit(n+i);
        h[2*i+1]|=bit(n+i);
        h[n+i]=bit(last)|bit(2*i)|bit(2*i+1);
        h[last]|=bit(n+i);
    }
    if(!paths<24>(h,last+1,n))return false;
    ++signs;
    static support::Test t;return !t.refuted(last+1,h,8);
}
struct Cover {''')
    rep('        ++stats.bare;', '''        ++stats.bare;
        if(stats.bare<FROM || stats.bare>TO)return;
        if(stats.bare%100==0)std::cerr<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<stats.left<<std::endl;''')
    rep('    // One row for every', '''    Set needExtra[19];
    bool constraints(Set& all) {
        Mask shared=0,live=0;
        for(Mask a:contexts) {shared|=a&live;live|=a;}
        for(Mask a:contexts)if((a&~shared)||size_of(a)==2){
            for(Mask v=a;v;v&=v-1){
                int y=first(v);
                if((g[y]&~a)&shared)continue;
                for(int j=0;j<n;j++)needExtra[y]|=var[y][j];
                if(needExtra[y].none())return false;
            }
        }
        return true;
    }
    // One row for every''')
    rep('        visit(all,Set{});',
        '        if(constraints(all)){index_rows();visit(all,Set{});}')
    rep('if (!Bounds(g,n,k).survives()) return;','if(!passes(g,n,k))return;')
    i=s.index('    void visit(Set free,Set chosen)')
    j=s.index('        if (options.none())',i)
    s=s[:i]+'''    #include "watch.hpp"
    void visit(Set free,Set chosen,int depth=0,int last=-1) {
        ++stats.nodes;
        if(stats.nodes%10000000==0)std::cerr<<"inside "<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<signs<<" "<<stats.left<<std::endl;
        if (!acyclic()) return;
        Set options;
        size_t least=edge_limit+1;
        for(int i=0;i<n;++i)if(needExtra[i].any() && (needExtra[i]&chosen).none()){
            Set avail=needExtra[i]&free;
            if(avail.none())return;
            if(least>1&&avail.count()<least){
                least=avail.count();options=avail;
            }
        }
        if (!lex_rows(free,chosen,options,least) ||
            !unmet(free,chosen,options,least,depth,last)) return;               // some selected edge is redundant
'''+s[j:]
    rep('visit(rest,chosen|var[x][y]);','visit(rest,chosen|var[x][y],depth+1,e);')
    rep('        survivors+=stats.left;', '''        std::cerr<<"survive signs "<<signs<<std::endl;
        survivors+=stats.left;''')
    return s


def build(work):
    d=Path(work)
    (d/'support.hpp').write_text(domains())
    src=d/'check.cpp'
    src.write_text(source())
    exe=d/'check'
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',
                    '-DKS_ENUM18','-DFROM=1','-DTO=1000000','-I',ROOT,'-I',ROOT/'base-types',
                    src,'-o',exe],check=True)
    return exe


def check3(path):
    assert Path(path).read_text().splitlines()==[
        'n bare nodes covers tests survivors',
        '19 14249 1252749210 39211766 38192959 0']
    print('All three-pair cases clear.')


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log',type=Path,help='check an existing complete log')
    args=parser.parse_args()
    if args.log:
        check3(args.log)
        return
    with tempfile.TemporaryDirectory() as work:
        exe=build(work)
        path=Path(work)/'result'
        with path.open('w') as f:
            subprocess.run([exe,'19','3','3'],stdout=f,check=True)
        print(path.read_text(),end='')
        check3(path)


if __name__=='__main__':
    main()
