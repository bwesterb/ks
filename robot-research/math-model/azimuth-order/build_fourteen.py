"""101zk. Use the external checker of 101zj at T=14."""
import os
from pathlib import Path
import subprocess
import sys

import build_external

HERE = Path(__file__).resolve().parent


def build(work):
    build_external.build(work)
    s = (work/'external_edges.cpp').read_text()

    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1
        s = s.replace(a, b)

    replace('101zj. Input comes from external_frames.py.',
            '101zk. Input comes from fourteen_frames.py.')
    replace('29<=N && N<=30 && NT==15', '27<=N && N<=30 && NT==14')
    replace('if(r[x]>NT-11)', 'if(r[x]>NT-10)')
    replace('if(d[x]>N-20)', 'if(d[x]>N-20-(r[x]==NT-10))')
    replace('"external_orders.hpp"', '"fourteen_orders.hpp"')
    (work/'fourteen_edges.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3',
                    '-march=native', '-I', work, '-I', HERE,
                    work/'fourteen_edges.cpp', '-o', work/'fourteen_edges'],
                   check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    build(Path(sys.argv[1]).resolve())
