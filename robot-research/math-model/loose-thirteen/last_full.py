"""094i. Generate the 000 and 001 full-basis cases and build the residual solver."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'eight-off'))
import residual


def solver():
    s = residual.source(False)

    def sub(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    # Even outside the root, an ordinary ray with four private mates
    # requires two more neighbours, by 093 on the remaining 24 rays.
    sub('if(!z && r[x]==NT-10)need[x]=2;', 'if(!z && r[x]==2)need[x]=2;')
    sub('struct State{', '''int rootProfile,bestCap;
struct State{''')
    # The axes have all their neighbours already. For a full basis
    # each digit is the number of ordinary mates on the other basis
    # of one of its axes. k0 also counts the two other axes.
    sub('        if(!bridge())return false;', '''        assert(N==29 && NT==13 && axis[3]>=0 && !high);
        rootProfile=k0[26]+k0[27]+k0[28];
        bestCap=k[26]+k[27]+k[28];
        assert(rootProfile==6 || rootProfile==7);
        if(!bridge())return false;''')
    # B.missing = NT-1 + sum(r-1), so NT+2 means full.
    sub('            if(d>N-12 ||', '''            if(B.missing==NT+2){
                auto [x,y,z]=B.slot;
                if(k0[x]+k0[y]+k0[z]==rootProfile && k[x]+k[y]+k[z]>bestCap)return false;
            }
            if(d>N-12 ||''')
    return s


def build(work):
    work.mkdir(parents=True, exist_ok=True)
    s = (HERE/'flat.cpp').read_text()
    a = 'if(!shared && d[i]==T-10)need=2;'
    assert s.count(a) == 1
    s = s.replace(a, 'if(!shared && d[i]==2)need=2;')
    (work/'generate.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-march=native', '-O3',
                    work/'generate.cpp', '-o', work/'generate'], check=True)
    residual.run.seven.source = solver
    residual.run.seven.build(work, 13)


def paths():
    from matching import cases
    from shape import reduce_shape
    count = 0
    for i, line, full, size, choices in cases():
        if not full and size < 6:
            p, cycle = reduce_shape(line)
            assert size == 5 and all(a == 0 for n, a in p)
            assert sum(n % 2 for n, a in p) + cycle % 2 == 3
            print(i, *(n for n, a in p), '+', cycle, 'matchings', len(choices))
            count += 1
    assert count == 15


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    if len(sys.argv) > 1:
        build(Path(sys.argv[1]).resolve())
    else:
        paths()
