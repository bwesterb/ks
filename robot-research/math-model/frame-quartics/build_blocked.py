"""101q. Add a squared-cosine interval check at leaves of box_edges."""
import os
from pathlib import Path
import subprocess
import sys

import build_box

HERE = Path(__file__).resolve().parent


def build(work):
    build_box.build(work)
    s = (HERE/'box_edges.cpp').read_text()

    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1
        s = s.replace(a, b)

    s = '#include "squared_intervals.hpp"\n'+s
    replace('long long records=0,', 'long long intervals=0, records=0,')
    replace('        ++leaves;', '''        ++intervals;
        static cosine::Test test;
        if(test.refuted(N,h.adj,34))return;
        ++leaves;''')
    replace('<<" leaves "<<leaves', '<<" intervals "<<intervals<<" leaves "<<leaves')
    (work/'blocked_edges.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    '-I', work, '-I', HERE.parent, work/'blocked_edges.cpp',
                    '-o', work/'blocked_edges'], check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    build(Path(sys.argv[1]).resolve())
