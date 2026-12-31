"""Centre and private comparisons for 066e. Python 3 and a C++17 compiler."""
from itertools import combinations_with_replacement, groupby, product
from pathlib import Path
import tempfile
import subprocess
import sys
import os

from ring_angle import b


def splits(line):
    h = list(b.family(29))[line-1]
    keys,codes,o = b.data(h)
    assert len(codes)==7 and o==0
    z = sum(c//10+c%10 for c in codes)
    lo = {0:2, 10:1, 11:0, 20:1, 21:0}
    choices = [combinations_with_replacement(range(lo[c],5-c//10-c%10),len(list(group)))
               for c,group in groupby(codes)]
    for parts in product(*choices):
        m = sum(parts,())
        M = sum(m)
        u = sum(b.price(c,t) for c,t in zip(codes,m))
        R = sum(min(t,2) for c,t in zip(codes,m) if c>=20)
        for E in range(27):
            d = 2*E-M
            for H in range(max(0,d-44),d-22+1):
                D = H+44-d
                r = b.A*d-129284*H+u-b.savings(keys,0,3)[D]-b.UNIT
                v = (25*145450*d-63500*H+17*(u-b.savings(keys,1,3)[D])
                     +8*(446582*M+122963*z-57000*R)-25*b.UNIT)
                if r>=0 and v>=0:
                    assert E==26 and H==0
                    yield codes,m,D


# Indexed by code, then m, then q.
PRICE = {
    0: {2:(437800,449400,467500)},
    10:{1:(374400,388500), 2:(531350,562400)},
    11:{0:(307000,), 1:(517900,538500)},
    20:{1:(461900,470000), 2:(601480,)},
    21:{0:(459000,), 1:(597400,)},
}


def deficit(codes,m,D):
    s = sum(c//10+c%10 for c in codes)//2
    P = [PRICE[c][a] for c,a in zip(codes,m)]
    private = 22*289060 - (136960-3100)*D
    worst = 0
    for q in product(*(range(len(t)) for t in P)):
        if sum(q)%2 or 2*max(q)>sum(q):
            continue
        U = 66-7-s-26-sum(m)-sum(q)//2
        total = private + sum(t[k] for t,k in zip(P,q)) + 15850*U + 94500
        worst = max(worst,total)
    return 10**7-worst


def cap():
    turns = b.ROOT/'turn-count'
    src = (turns/'check_many.cpp').read_text()
    i = src.index('const Task tasks[]={')
    j = src.index('};', i)+2
    src = src[:i]+"""const Task tasks[]={
        {2,0,1,0,465000},
        {-1,0,2,2,282860},
        {-2,0,2,2,329360},
    };"""+src[j:]
    def change(a,c):
        nonlocal src
        assert src.count(a)==1
        src = src.replace(a,c)
    change('return centre() && z()+m+q==4;', 'return centre();')
    change('(t.side && i>=t.q ? 3 : 0)', '(t.first==-2 && i==1 ? 1 : 0)')
    change('if (i<t.q) val+=int((2625LL', 'if (t.first!=-2 || i==0) val+=int((2625LL')
    change('bool ordered(const Box &p) {','bool ordered(const Box &p) { if(t.first==-2)return true;')
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)/'single.cpp'
        source.write_text(src)
        exe = source.with_suffix('')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',
                        source,'-o',exe],check=True)
        data = subprocess.check_output([sys.executable,'-B',turns/'sample_many.py'])
        subprocess.run([exe],input=data,check=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for line in (39,43,46,47):
        rows = list(splits(line))
        diff = min(deficit(*row) for row in rows)
        print(line, rows[0][0], len(rows), diff, flush=True)
        assert diff>0
    cap()
