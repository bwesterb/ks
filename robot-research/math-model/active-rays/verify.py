"""Reproduce the enumeration in 028. Requires geng and a C++17 compiler."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from example import verify

# Input connected square-free graphs, eligible graphs, covering matchings,
# candidates after the combinatorial reductions, expected survivors.
EXPECTED = {
     3: (1, 0, 0, 0, 0),
     4: (0, 0, 0, 0, 0),
     5: (2, 1, 0, 0, 0),
     6: (3, 1, 2, 0, 0),
     7: (10, 3, 3, 0, 0),
     8: (28, 8, 25, 0, 0),
     9: (112, 29, 72, 0, 0),
    10: (533, 134, 632, 51, 0),
    11: (3126, 787, 4286, 77, 0),
    12: (22707, 5960, 48513, 1200, 0),
    13: (199507, 55924, 606895, 7005, 0),
    14: (2090509, 630510, 9856308, 80249, 0),
    15: (25757799, 8365597, 184280243, 949386, 1),
}


def isomorphic(a, b):
    # The last vertex in each augmented graph represents the state.
    if len(a) != len(b):
        return False

    def extend(f):
        if len(f) == len(a):
            return True
        i = max(set(range(len(a))) - f.keys(),
                key=lambda i: sum(a[i] >> k & 1 for k in f))
        for j in set(range(len(b))) - set(f.values()):
            if a[i].bit_count() != b[j].bit_count():
                continue
            if all((a[i] >> k & 1) == (b[j] >> f[k] & 1) for k in f):
                if extend({**f, i:j}):
                    return True
        return False
    return extend({len(a)-1:len(b)-1})


def check_output(lines):
    target = verify()
    counts = {}
    survivors = []
    for line in lines:
        if line.startswith('survivor'):
            _, n, u, t, *masks = line.split()
            assert (int(n),int(u),int(t)) == (15,7,4)
            assert isomorphic(list(map(int,masks)),target)
            survivors.append(line)
        else:
            n, *counts_n = map(int,line.split())
            assert n not in counts
            counts[n] = tuple(counts_n)
    assert counts == EXPECTED, counts
    assert len(survivors) == 1
    print('All orders checked. The unique survivor agrees with set20.')


def run():
    geng = os.environ.get('GENG') or shutil.which('geng') or shutil.which('nauty-geng')
    if not geng:
        raise SystemExit('Set GENG to the path to the geng executable')
    lines = []
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'check'
        cpp = Path(__file__).with_name('check.cpp')
        subprocess.run([os.environ.get('CXX','g++'), '-std=c++17', '-O3',
                        str(cpp), '-o', str(exe)],check=True)
        for n in EXPECTED:
            cmd = [geng, '-q', '-c', '-f', '-d2', str(n)]
            with subprocess.Popen(cmd,stdout=subprocess.PIPE) as p:
                out = subprocess.run([str(exe),str(n)],stdin=p.stdout,
                                     check=True,stdout=subprocess.PIPE,text=True)
                p.stdout.close()
                if p.wait() != 0:
                    raise RuntimeError(cmd)
            print(out.stdout,end='',flush=True)
            lines.extend(out.stdout.splitlines())
    check_output(lines)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if sys.argv[1:] == ['--compare']:
        check_output(sys.stdin)
    else:
        run()
