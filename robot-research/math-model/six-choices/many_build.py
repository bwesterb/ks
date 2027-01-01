"""Build the 097e frame and contact programs at T = 12."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent
sys.path.insert(0, str(MODEL/'eight-off'))
import residual


def solver(t):
    s = residual.source(t < 14)

    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    # kind records the number of selected interiors in indices
    # 0..kind-1. The selected normals use indices n..n+5-kind.
    replace('            if(y<n?colour[x]==colour[y]', '''            if(x<kind && (y<kind || (y>=n && y<n+6-kind)))continue;
            if(y<n?colour[x]==colour[y]''')
    replace('        int a=after(x,y),b=after(y,x);', '''        if((N<=29 || NT>=14)&&r[x]+r[y]>NT-9)return false;
        int a=after(x,y),b=after(y,x);''')
    replace('constexpr int Limit=22;', 'constexpr int Limit=24;')
    replace('(kind==8||kind==9)', '(1<=kind&&kind<=3)')
    return s


def build(work, t):
    work.mkdir(parents=True, exist_ok=True)
    compiler = [os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                '-I', work, '-I', MODEL, f'-DNT={t}']
    for name, flag in [('under29', '-DNHI=28'), ('thirty', '-DNLO=30')]:
        subprocess.run(compiler+[flag, HERE/'many_frames.cpp', '-o', work/name], check=True)

    h = (MODEL/'interior/log_order.hpp').read_text()
    for a, b in [('Limit<=14', 'Limit<=24'), ('0x55555555', '0x5555555555555555ULL'),
                 ('0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL'), ('MaxEdges=45', 'MaxEdges=80')]:
        assert h.count(a) == 1
        h = h.replace(a, b)
    (work/'log_order.hpp').write_text(h)
    (work/'run.cpp').write_text(solver(t))
    subprocess.run(compiler+[work/'run.cpp', '-o', work/f'run{t}'], check=True)


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve(), 12)
