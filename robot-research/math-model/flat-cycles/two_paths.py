"""Degree splits and one local test in 066c. Python 3 and a C++17 compiler."""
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
    assert codes == (10,)*4+(11,)*3 and o == 0
    for E,M,H,D,_,_ in b.allowed(29,h,True):
        if E != 26:
            continue
        choices = [combinations_with_replacement(range(int(c==10),4-int(c==11)), len(list(group)))
                   for c,group in groupby(codes)]
        for a,z in product(*choices):
            if sum(a+z) != M:
                continue
            d = 52-M
            u = sum(b.price(c,t) for c,t in zip(codes,a+z))
            r = b.A*d-129284*H+u-b.savings(keys,0,3)[D]-b.UNIT
            v = (25*145450*d-63500*H+17*(u-b.savings(keys,1,3)[D])
                 +8*(446582*M+122963*10)-25*b.UNIT)
            if r>=0 and v>=0:
                yield a,z,H,D


def deficit(a,z,H,D):
    assert max(a)<=2 and z.count(2)<=1 and max(z)<=2
    assert H<=1 and D<=1
    if H:
        assert a+z == (1,)*7 and D==0
    M = sum(a+z)
    cc = a.count(1)//2
    shared = (a.count(1)*374400 + a.count(2)*531350
              + z.count(0)*307000 + z.count(1)*517900 + z.count(2)*589900
              + 2*cc*(388500-374400))
    private = 22*289060 + 50640*H - 136960*D + 3100*D + 27200*z.count(2)
    U = 66-7-5-26-M-cc
    return 10**7 - 15850*U - 94500 - shared - private


def cap():
    turns = b.ROOT/'turn-count'
    src = (turns/'check_many.cpp').read_text()
    i = src.index('const Task tasks[]={')
    j = src.index('};', i)+2
    src = src[:i]+'const Task tasks[]={{1,0,1,1,388500}};'+src[j:]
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
    first = set(splits(26))
    second = set(splits(30))
    assert second <= first and len(first)==9 and len(second)==7
    for row in sorted(first):
        print(*row, deficit(*row), 30 if row in second else '-')
        assert deficit(*row)>0
    cap()
