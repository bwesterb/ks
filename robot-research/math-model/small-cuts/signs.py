"""Verify the not-all-equal trade-off on 15 and 16 rays, for 054."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

from boundary import ROOT, boundary, unordered, triangles
from examples import cubic


def contradicted(g):
    # Bit 0 represents the constant. Bit 1+i*n+j represents the negative
    # sign of <i,j>, indices in increasing order. Zero inner products
    # are known from the graph and never receive sign variables.
    n=len(g)

    def term(i,j):
        return 1 << (1+min(i,j)*n+max(i,j))

    # Each row requires at least one of its affine forms to vanish.
    rows=set()
    for b in triangles(g):
        for i,j in combinations([x for x in range(n) if not b>>x&1],2):
            signs=[term(i,k)^term(j,k) for k in range(n)
                   if b>>k&1 and not (g[i]|g[j])>>k&1]
            if not g[i]>>j&1:
                signs.append(1^term(i,j))
            if signs:
                rows.add(tuple(1^signs[0]^s for s in signs[1:]))

    # Eliminate affine equations over F_2. When only one possible form
    # remains in a row it becomes an equation. A contradiction is sufficient.
    pivots={}

    def reduce(form):
        free=0
        while form>1:
            k=form.bit_length()
            if k in pivots:
                form ^= pivots[k]
            else:
                leading=1<<(k-1)
                form ^= leading
                free ^= leading
        return free ^ form

    while True:
        size=len(pivots)
        for row in rows:
            forms={reduce(f) for f in row}
            if 0 in forms:
                continue
            forms.discard(1)
            if not forms:
                return True
            if len(forms)==1:
                form=forms.pop()
                pivots[form.bit_length()]=form
        if size==len(pivots):
            return False


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        source=ROOT/'connectivity'/'low_degree_mates.cpp'
        gen,inspect=work/'covered',work/'ternary'
        for src,exe in [(source,gen),(Path(__file__).with_name('ternary.cpp'),inspect)]:
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20',
                            src,'-o',exe],check=True)
        with subprocess.Popen([gen,'--list','16'],stdout=subprocess.PIPE) as proc:
            data=subprocess.check_output([inspect],stdin=proc.stdout,text=True)
            proc.stdout.close()
            assert proc.wait()==0

    expected={(15,5):(2093,0),(15,6):(38830,12),(15,7):(12958,96),
              (15,8):(342,17),(15,9):(3,0),(15,10):(1,0),
              (16,6):(194761,5),(16,7):(264464,867),
              (16,8):(28861,0),(16,9):(369,0),(16,10):(3,0)}
    totals={}
    hits=Counter()
    left=Counter()
    for line in data.splitlines():
        if line.startswith('total '):
            n,t,num,count=map(int,line.split()[1:])
            totals[n,t]=(num,count)
            continue
        n,t,i,j,k,*g=map(int,line.split())
        assert len(g)==n and len(triangles(g))==t
        assert boundary(g,(i,j,k))==set(range(1,7))
        hits[n,t]+=1
        if not contradicted(g):
            assert unordered(g,(i,j,k),cubic(),(3,5,7))
            left[n,t]+=1
    assert totals==expected
    assert hits==Counter({k:v[1] for k,v in totals.items()})
    assert left==Counter({(15,8):1})
    for key in sorted(totals):
        if key[0]==15 or key[1]<=7:
            print(*key,*totals[key],left[key])


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
