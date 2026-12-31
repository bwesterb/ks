"""Degree splits and angular checks for 066h. Python 3 and a C++17 compiler."""
from itertools import combinations_with_replacement, groupby, product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

import ordinary_comparison as earlier

b = earlier.b
PRICE = {c: row.copy() for c,row in earlier.PRICE.items()}
PRICE[0].update({2:(434000,446000,461000), 3:(542820,575300), 4:(627600,)})
PRICE[10][3] = (596000,)
PRICE[11][2] = (589900,)


def splits(line,E):
    h = list(b.family(29))[line-1]
    keys,codes,o = b.data(h)
    assert len(codes)==7 and o==0
    z = sum(c//10+c%10 for c in codes)
    assert 20 not in codes or E<=27 or (line==52 and codes==(0,)*4+(20,)*3)
    lo = {0:2, 10:1, 11:0, 20:1}
    choices = [combinations_with_replacement(range(lo[c],5-c//10-c%10),len(list(g)))
               for c,g in groupby(codes)]
    for parts in product(*choices):
        m = sum(parts,())
        M = sum(m)
        u = sum(b.price(c,t) for c,t in zip(codes,m))
        R = sum(min(t,2) for c,t in zip(codes,m) if c>=20)
        d = 2*E-M
        for H in range(max(0,d-44),d-22+1):
            D = H+44-d
            r = b.A*d-129284*H+u-b.savings(keys,0,3)[D]-b.UNIT
            v = (25*145450*d-63500*H+17*(u-b.savings(keys,1,3)[D])
                 +8*(446582*M+122963*z-57000*R)-25*b.UNIT)
            if r>=0 and v>=0:
                assert H<=1
                yield codes,m,H,D


def deficit(line,E,codes,m,H,D):
    s = sum(c//10+c%10 for c in codes)//2
    private = 22*289060 + (50640+2*13600)*H - (136960-3100)*D
    worst = 0
    for q in product(*(range(1+min(t,4-t-c//10-c%10)) for c,t in zip(codes,m))):
        if sum(q)%2 or 2*max(q)>sum(q):
            continue
        need = sum(v for c,t,v in zip(codes,m,q) if c and (c,t)!=(10,1))
        if need>sum(v for c,v in zip(codes,q) if not c):
            continue  # 066g
        rebate = 0
        if line==52:
            a = sum(q[:4])
            h = sum(q[4:])
            if h>1 or a>6+h or (a==6 and 0 in q[:4]):
                continue
            if a==7:
                assert h==1 and sorted(q[:4])==[1,2,2,2]
                rebate = 461000+470000-401500-515500
        U = 66-7-s-E-sum(m)-sum(q)//2
        total = private+15850*U+94500-rebate
        total += sum(PRICE[c][t][v] for c,t,v in zip(codes,m,q))
        worst = max(worst,total)
    return 10**7-worst


def cap():
    turns = b.ROOT/'turn-count'
    src = (turns/'check_many.cpp').read_text()
    i = src.index('const Task tasks[]={')
    j = src.index('};', i)+2
    plain = src[:i]+"""const Task tasks[]={
        {0,0,2,0,347200}, {0,0,2,1,402600}, {0,0,2,2,461000},
    };"""+src[j:]
    dual = src[:i]+"""const Task tasks[]={
        {0,0,2,2,401500}, {2,0,1,1,515500},
    };"""+src[j:]
    # The first blocker is the opposite centre in the special comparison.
    # No ordering among blockers is allowed when their strengths differ.
    for old,new in (('(!t.saturated() && i>=t.q ? 2 : 0)',
                     '(i==0 ? (t.first==2 ? 1 : 2) : 0)'),
                    ('if (i!=t.q && p', 'if (false && i!=t.q && p')):
        assert dual.count(old)==1
        dual = dual.replace(old,new)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)/'local.cpp'
        exe = source.with_suffix('')
        data = subprocess.check_output([sys.executable,'-B',turns/'sample_many.py'])
        for text in (plain,dual):
            source.write_text(text)
            subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',
                            source,'-o',exe],check=True)
            subprocess.run([exe],input=data,check=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for line,E in [(33,27),(41,27),(44,27),(45,28),(51,27),(52,28),(53,28)]:
        rows = list(splits(line,E))
        diff = min(deficit(line,E,*row) for row in rows)
        print(line,E,rows[0][0],len(rows),sum(row[2] for row in rows),diff,flush=True)
        assert diff>0
    cap()
