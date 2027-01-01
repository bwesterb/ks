"""091d. Try two simultaneous zeros on twenty-one real rays."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import small_contexts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


EXPECTED = {
    2: (23705, 70752706, 1166555, 1161887, 571229),
    3: (11693, 471864744, 11249046, 11109141, 4726237),
    4: (3063, 549024333, 16547813, 16277480, 6077296),
    5: (662, 220061837, 4616484, 4559833, 1300868),
    6: (137, 29965144, 305388, 299441, 73726),
    7: (29, 388790, 10394, 10394, 1306),
    8: (6, 17767, 258, 258, 41),
}


def build_source():
    s = small_contexts.generator()
    def rep(a,b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a,b)
    rep('struct Cover {', '#include "pair_normals.hpp"\nstruct Cover {')
    rep('if (!seen.insert(key(g,n)).second) return;',
        'if(!two_groups(g,n,k)||!seen.insert(key(g,n)).second)return;')
    rep('        if(t+k==10)return;', '''        if(t+k==10 || std::count(g.begin(),g.begin()+n,0)>3*(10-t-k))return;''')
    rep('        ++stats.bare;', '        ++stats.bare;if(stats.bare%200==0)std::cerr<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<stats.left<<std::endl;')
    rep('        ++stats.nodes;', '''        ++stats.nodes;
        if(stats.nodes%5000000==0)std::cerr<<"inside "<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<stats.left<<std::endl;''')
    rep('    // One row for every', (HERE/'two_labels.inc').read_text()+'''
    Set needExtra[19];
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
    rep('        visit(all,Set{});','        if(constraints(all))partitions(all);')
    rep('if (!Bounds(g,n,k).survives()) return;','if(!survive())return;')
    rep('        if (!acyclic() || !ordered(free,chosen)) return;', '''        if (!acyclic() || !ordered(free,chosen)) return;
        int cap[2]{};
        for(int i=0;i<2*k;i++)cap[group[i]]+=std::max(2,size_of(g[i]));
        if(cap[0]>n||cap[1]>n)return;
        if(cap[0]==n||cap[1]==n)for(int i=0;i<2*k;i++)if(cap[group[i]]==n&&size_of(g[i])>=2)free&=~incident[i];''')
    rep('        if (chosen!=unique)', '''        for(int i=0;i<n;++i)if(needExtra[i].any() && (needExtra[i]&chosen).none()){
            Set avail=needExtra[i]&free;
            if(avail.none())return;
            if(least>1&&avail.count()<least){
                least=avail.count();options=avail;
            }
        }
        if (chosen!=unique)''')
    rep('Set rest=free;', 'Set rest=free&~invalidate[e];')
    rep('        ++stats.left;', '''        ++stats.left;
        std::cout<<"group";for(int i=0;i<k;i++)std::cout<<" "<<group[2*i];std::cout<<std::endl;''')
    rep('        survivors+=stats.left;', '''        std::cout<<"unique "<<unique_trials<<std::endl;
        survivors+=stats.left;''')
    return s


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts',nargs='*',type=int)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        w=Path(td)
        source=w/'two.cpp'
        source.write_text(build_source())
        exe=w/'two'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',
                        '-DKS_ENUM18','-I',ROOT,'-I',ROOT/'base-types',source,'-o',exe],check=True)
        for k in args.counts or range(2,9):
            assert 2<=k<=8
            result=subprocess.check_output([exe,'19',str(k),str(k)],text=True)
            print(k,result,flush=True)
            header,line,unique=result.splitlines()
            assert header=='n bare nodes covers tests survivors'
            assert line.split()[0]=='19' and line.split()[-1]=='0'
            assert unique.startswith('unique ')
            assert (*map(int,line.split()[1:-1]),int(unique.split()[1])) == EXPECTED[k]


if __name__=='__main__':
    main()
