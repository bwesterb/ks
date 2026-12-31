"""057zzf. Five active pairs at each degree-four mate of a forced one.
Give the order-18 log through k=4 first, then the order-17 log(s).
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'connectivity'))
import four_horizontal as hor
from four_horizontal import seventeen, sixteen


def check(exe,paths,n):
    counts,old = seventeen.read(paths,n)
    wanted = {17:[776579,1477789357,133530797,28323801,16765],
              18:[1442629,1842132509,208880102,69499037,18813]}
    assert counts == wanted[n]
    if n == 18:
        assert all(len(g) <= n+5 for g in old)
    unique = {}
    for g in old:
        unique.setdefault(seventeen.relabel(g,n),g)
    print(n,'grouped inputs',len(unique),flush=True)
    for p in (1,2):
        assigned = []
        for g in unique.values():
            h,pairs = hor.active_data(g,n)
            for H in hor.assignments(h,pairs,4,p):
                if sum(bool(t) for t in H) >= 3:
                    assigned.append(hor.with_labels(h,H,p))
        for d in (1,8,34):
            left = sixteen.survivors(exe,assigned,d)
            print(n,p,'depth',d,len(assigned),'to',len(left),flush=True)
            assigned = left
            if not left:
                break
        if n == 17:
            extra = [q for g in assigned for q in hor.plus_one(g)]
            assigned = sixteen.survivors(exe,extra,34)
            print(n,p,'one more active ray',len(extra),'to',len(assigned),flush=True)
        hor.check_extensions(exe,assigned,n,p)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp','-o',exe],check=True)
        check(exe,sys.argv[2:],17)
        check(exe,sys.argv[1:2],18)


if __name__ == '__main__':
    main()
