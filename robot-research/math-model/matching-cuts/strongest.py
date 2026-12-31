"""Use a basis of maximum k sum from a specified class. See 090b."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'flat-cycles'))
import rooted
from ordinary_pair import build, replace_once


def solver(ordinary_axes=2):
    # The caller must justify absence of extra pairs with two
    # ordinary ends, and that all alternatives are eligible roots.
    assert ordinary_axes in (2,3)
    s = rooted.source(33)
    s = replace_once(s,'N==29 && r[x]==2 && r[y]==2 && (a>3||b>3)','r[x]==2 && r[y]==2')
    s = replace_once(s,'r[x]==2 && !z && N==29','r[x]==2 && !z && N<=30')
    if ordinary_axes == 3:
        s = replace_once(s,'kind==14','kind==10')
        s = replace_once(s,'r[axis[3]]==1','r[axis[3]]==2')
    s = replace_once(s,'struct State{',(HERE/'equivalent.hpp').read_text()+'\nstruct State{')
    s = replace_once(s,'    bool degrees()const{','''    bool frame(){
        for(unsigned v=equiv;v;v&=v-1){
            auto& a=context[countr_zero(v)].slot;
            int d=firstsum-k[a[0]]-k[a[1]]-k[a[2]];
            if(d<0)return false;
            for(int x:a)cap[x]=min<int>(cap[x],k[x]+d);
        }
        return true;
    }
    bool degrees()const{''')
    s = replace_once(s,'        logs.fill();','''        equivalent();
        firstsum=k[axis[1]]+k[axis[2]]+k[axis[3]];
        if(!frame())return false;
        logs.fill();''')
    s = replace_once(s,'return degrees()&&logs.ok();','return frame()&&degrees()&&logs.ok();')
    s = replace_once(s,'    Row pool=h.open;', '''    if(incoming>=0)for(int j=0;j<W;j++)h.open.w[j]&=~conflict[incoming].w[j];
    Row pool=h.open;''')
    return s
