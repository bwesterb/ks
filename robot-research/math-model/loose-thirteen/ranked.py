"""094g. Choose a maximal extra pair, then search the nine bases off it."""
import os
from pathlib import Path
import subprocess
import sys

import inside
sys.path.insert(0, str(inside.HERE.parent/'eight-off'))
import residual


def ranked(small):
    s = residual.source(False)

    def sub(a,b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a,b)

    sub('struct State{','''int root_type,root_sum;
int typ(int x,int y){
    if(r[x]!=2||r[y]!=2)return -1;
    return 3*min(k0[x],k0[y])+max(k0[x],k0[y]);
}
int limiting(int x,int y){return typ(x,y)==root_type?root_sum:NT-4;}
struct State{''')
    sub('if(a>cap[x]||b>cap[y]||a+b>NT-4)return false;', 'if(a>cap[x]||b>cap[y]||typ(x,y)>root_type||a+b>limiting(x,y))return false;')
    sub('cap[z],NT-4-a','cap[z],limiting(x,z)-a')
    sub('        for(int j=start_axes;j<N;j++)for(int i=n;i<j;i++)','''        assert(axis[3]<0 && NT==13 && N==29);
        root_type=typ(axis[1],axis[2]);
        root_sum=22-u[1]-u[2];
        assert(4<=root_sum && root_sum<=9);
        for(int j=start_axes;j<N;j++)for(int i=n;i<j;i++)''')
    sub('        if(!bridge())return false;', '''        assert(k[axis[1]]+k[axis[2]]==root_sum);
        assert(u[1]<9 && u[2]<9);
        if(!bridge())return false;''')
    if not small:
        return s

    # For 11, 02, 01 and 00 require two extra neighbours at z = 0.
    # Record all six-edge matchings as additional mandatory rows.
    sub('!z && r[x]==NT-10','!z && r[x]==2')
    sub('struct State{','''RaySet near6[210];
int tn=0;
void choose6(RaySet left,RaySet used,int d){
    if(d==6){
        assert(tn<210);
        near6[tn++]=used;
        return;
    }
    while(popcount(left)>=6-d){
        int x=countr_zero(left);
        RaySet bad=0;
        for(RaySet t=homes[x];t;t&=t-1)bad|=bases[countr_zero(t)];
        left&=left-1;
        choose6(left&~bad,used|rbit(x),d+1);
    }
}
struct State{''')
    sub('        return true;\n    }\n};\n// Find an independent', '''        RaySet O=0;
        for(int i=0;i<N;i++)if(r[i]==2)O|=rbit(i);
        tn=0;
        choose6(O,0,0);
        return true;
    }
};
// Find an independent''')
    sub('        search(rbit(NT)-1,0,0,0,0);','''        for(int j=0;j<tn;j++){
            int t=0;
            for(RaySet u=near6[j];u;u&=u-1){
                int x=countr_zero(u);
                if(blocked[x]&(u-1)&u){t=MAXE+1;break;}
                t+=popcount(possible[x]&(u-1)&u);
            }
            if(!t)return false;
            if(t<least){least=t;p=near6[j];}
        }
        search(rbit(NT)-1,0,0,0,0);''')
    return s


def build(work, restriction):
    inside.build(work, restriction)
    for small, name in [(False,'large'),(True,'small')]:
        path = work/name
        path.mkdir(exist_ok=True)
        s = (work/'inside.cpp').read_text()
        if small:
            before = '!shared && d[i]==T-10'
            assert s.count(before)==1
            s = s.replace(before, '!shared && d[i]==2')
        (path/'gen.cpp').write_text(s)
        subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                        path/'gen.cpp', '-o', path/'gen'], check=True)
        residual.run.seven.source = lambda: ranked(small)
        residual.run.seven.build(path, 13)


def emit(key):
    count = 0
    for s, p, ws, ns, images in inside.records(key):
        if not s[0] or not s[1]:
            continue
        print(*s, p, *ws, *ns, len(images))
        for a,b in images:
            print(*a, *b)
        count += 1
    print(key, count, file=sys.stderr)


if __name__=='__main__':
    if sys.argv[1]=='build':
        restriction = sys.argv[3] if len(sys.argv)>3 else 'simple'
        build(Path(sys.argv[2]).resolve(), restriction)
    else:
        emit(sys.argv[1])
