"""097d. Generate the one-interior-centre searches."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'eight-off'))
import residual


def solver(t):
    if t == 12:
        return residual.run.solver()
    s = residual.source(t < 14)

    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    replace('            if(y<n?colour[x]==colour[y]', '''            if(!x && y>=n && y<n+5)continue;
            if(y<n?colour[x]==colour[y]''')
    replace('        int a=after(x,y),b=after(y,x);', '''        if((N<=29 || NT>=14)&&r[x]+r[y]>NT-9)return false;
        int a=after(x,y),b=after(y,x);''')
    if t == 14:
        replace('            avail[x]=x<start_axes?', '''            if(2*r[x]+m0[x]>N-20-(r[x]==NT-10))return false;
            avail[x]=x<start_axes?''')
    return s


if __name__ == '__main__':
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True, exist_ok=True)
    for t in map(int, sys.argv[2:]):
        assert t in (12, 13, 14)
        subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                        f'-DNT={t}', HERE/'one_frames.cpp', '-o', work/f'frames{t}'], check=True)
        residual.run.seven.source = lambda: solver(t)
        residual.run.seven.build(work, t)
