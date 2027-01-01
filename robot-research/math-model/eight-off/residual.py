"""Build the 092c solver with the same input format as run.py."""
import os
from pathlib import Path
import subprocess
import sys
import run

HERE = Path(__file__).resolve().parent


def source(marks):
    s = run.solver()

    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    rep('    bool init(){', (HERE/'two_choices.inc').read_text()+'\n    bool init(){')
    rep('        logs.fill();', '        if(!bridge())return false;\n        logs.fill();')
    rep('if(nodes%5000000==0)', 'if(nodes%2000000==0)')
    if not marks:
        return s
    rep('26<=N','24<=N')
    rep('struct State{','RaySet tens; int old[30],single[30];\nstruct State{\n'+(HERE/'one_extra.inc').read_text())
    rep('        for(int x=0;x<N;x++){\n            int z=0;', '        tens=0;\n        for(int x=0;x<N;x++){\n            int z=0;')
    rep('            k[x]=k0[x]+need[x];','''            old[x]=z;
            if(r[x]==NT-10){
                tens|=rbit(x);
                if(1+2*r[x]-z>N-23)return false;
            }
            if(r[x]==1){
                int j=countr_zero(homes[x]);
                single[x]=0;
                for(auto a=bases[j];a;a&=a-1)single[x]+=r[countr_zero(a)]==1;
            }
            k[x]=k0[x]+need[x];''')
    rep('m[x]==1 && (adj[countr_zero(added[x])]&high)', 'm[x]==1 && need[x]<2 && second(x,countr_zero(added[x]))')
    rep('            avail[x]=x<start_axes?', '''            if(2*r[x]+m0[x]>N-20-(r[x]==NT-10))return false;
            avail[x]=x<start_axes?''')
    rep('            if(adj[j]&high)return','            if(second(i,j))return')
    rep('            if(r[x]==NT-10 && popcount(others)<19+(k[x]<=2))return false;\n','')
    return s


def build(work, t, marks):
    run.seven.source = lambda: source(marks)
    run.seven.build(work, t)


if __name__ == '__main__':
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    HERE/'eight.cpp', '-o', work/'eight'], check=True)
    for t in map(int, sys.argv[2:]):
        assert 12 <= t <= 14
        build(work, t, t < 14)
