"""Compile the box extension search with the 097c signs and 092 branching."""
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
MODEL = HERE.parent


def build(work):
    work.mkdir(parents=True, exist_ok=True)
    s = (MODEL/'six-choices/support_wedges.hpp').read_text()
    # Reserve up to 32 variables before at most 435 wedge signs.
    for a, b in [('limit=436', 'limit=512'), ('uint64_t,7', 'uint64_t,8'),
                 ('bool start(){\n        rollback({});',
                  'bool start(const unsigned *g,int n){'),
                 ('bool extend(int x,int y){',
                  'bool extend(int x,int y,const unsigned *g){')]:
        assert s.count(a) == 1
        s = s.replace(a, b)
    (work/'box_signs.hpp').write_text(s)

    s = (MODEL/'eight-off/choices.hpp').read_text().split('void solve(')[0]
    a = '            possible[x]|=rbit(y);'
    assert s.count(a) == 1
    s = s.replace(a, '''            if(depth%4==0){
                auto point=signs.p;
                bool ok=signs.extend(x,y,h.adj);
                signs.rollback(point);
                if(!ok){h.open.drop(i);continue;}
            }
''' + a)
    (work/'box_choices.hpp').write_text(s)

    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3',
                    '-march=native', '-I', work, HERE/'box_edges.cpp',
                    '-o', work/'box_edges'], check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    build(Path(sys.argv[1]).resolve())
