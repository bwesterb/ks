"""Build the eight-basis incidence generator and contact search for a given T."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'large-stars'))
import seven_contacts as seven

src=seven.source
def source():
    s=src()
    def rep(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    rep('kind==8 &&','(kind==8||kind==9) &&')
    rep('axis[3]>=0 || NT<=13','axis[3]>=0 || NT<=14')
    rep('r[x]<=NT-9','r[x]<=NT-10')
    rep('need[x]=(r[x]==1 || z<=1);','need[x]=(r[x]==1 || z<=1);\n            if(!z && r[x]==NT-10)need[x]=2;')
    rep('        int triangles=0;', '''        if(kind==9){
            int a=start_axes-2,b=start_axes-1;
            assert(axis[3]<0 && plane[a]==3 && plane[b]==3 && positive[a]!=positive[b]);
            assert(mate[a]<0 && mate[b]<0);
            if(!ok({a,b}))return false;
            push({a,b});mate[a]=b;mate[b]=a;
        }
        int triangles=0;''')
    rep('most[4], four[4]','most[4], four[4], five[4]')
    rep('popcount(b&four[i]);','popcount(b&four[i])+popcount(b&five[i]);')
    rep('most[i]=four[i]=0;','most[i]=four[i]=five[i]=0;')
    rep('            four[i]|=v&most[i];','            five[i]|=v&four[i];\n            four[i]|=v&most[i];')
    rep('        records++;','        records++;if(records%250000==0)cerr<<"progress "<<records<<" nodes "<<nodes<<" intervals "<<terminals<<endl;')
    return s


def solver():
    s = source()
    i = s.index('vector<Row> rows;')
    j = s.index('void read_input()')
    s = s[:i]+(HERE/'choices.hpp').read_text()+'\n'+s[j:]
    assert s.count('        conflicts(root);prepare(root);') == 1
    return s.replace('        conflicts(root);prepare(root);', '')


if __name__ == '__main__':
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    HERE/'eight.cpp', '-o', work/'eight'], check=True)
    seven.source = solver
    for t in sys.argv[2:]:
        assert 12 <= int(t) <= 15
        seven.build(work, int(t))
