"""092h and continuation. Rank bases by their number of interior triples."""
import os
from pathlib import Path
import subprocess
import sys

import nine
import residual


def generator(four):
    s = nine.source()

    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    rep('int d[30]{},deg[30]{};', 'int d[30]{},deg[30]{},w0[30]{};')
    rep('if(!shared && d[i]==T-10)need=2;', 'if(!shared && d[i]>=2)need=2;')
    rep('            deg[i]=2*d[i]', '''            w0[i]=k;
            deg[i]=2*d[i]''')
    rep('if(d[x]+d[y]+d[w]>7)return;', '''int total=d[x]+d[y]+d[w];
            if(total>7)return;
            if(total==7){
                int up=s[1]+s[2]+s[3]+8;
                if(w0[x]+w0[y]+w0[w]>up)return;
            }''')
    if four:
        rep('        f.repeat(0,f.p,0,0);', '''        if(f.s[1]>=2 && f.s[2]>=1 && f.s[3]>=1)
            f.repeat(0,f.p,0,0);''')
        rep('int up=s[1]+s[2]+s[3]+8;',
            'int up=(max({d[x],d[y],d[w]})==4) ? s[1]+s[2]+s[3]+8 : 14;')
    return s


def solver(four):
    s = residual.source(False)

    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    rep('struct State{', 'int rootGap;\nstruct State{')
    rep('if(!z && r[x]==NT-10)need[x]=2;', 'if(!z && r[x]>=2)need[x]=2;')
    rep('        if(!bridge())return false;', '''        assert(N==29 && NT==14 && !high && start_axes==26 && axis[3]>=0);
        rootGap=17-k[26]-k[27]-k[28];
        if(!bridge())return false;''')
    rep('            if(d>N-12 ||', '''            if(B.missing==17 && g<rootGap)return false;
            if(d>N-12 ||''')
    rep('        int a=after(x,y),b=after(y,x);', '''        if(r[x]+r[y]>5)return false;
        if((r[x]>=3&&m[x]>=8-2*r[x])||(r[y]>=3&&m[y]>=8-2*r[y]))return false;
        int a=after(x,y),b=after(y,x);''')
    if four:
        rep('            if(B.missing==17 && g<rootGap)return false;', '''            if(B.missing==17){
                int up=3;
                for(int u:B.slot)if(r[u]==4)up=rootGap;
                if(g<up)return false;
            }''')
    return s


def build(work, four):
    work.mkdir(parents=True, exist_ok=True)
    file = work/'ranked.cpp'
    file.write_text(generator(four))
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    file, '-o', work/'ranked'], check=True)
    residual.run.seven.source = lambda: solver(four)
    residual.run.seven.build(work, 14)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3 or sys.argv[1] not in ('four', 'all'):
        raise SystemExit('Use assertions.  ranked_nine.py four|all directory')
    build(Path(sys.argv[2]).resolve(), sys.argv[1] == 'four')
