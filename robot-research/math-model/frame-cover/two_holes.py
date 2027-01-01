"""Check the two-deletion estimates of 062d. Standard Python 3 and C++20."""
from fractions import Fraction
from functools import lru_cache
from itertools import product, permutations, combinations_with_replacement
from math import factorial
from pathlib import Path
import os
import subprocess
import tempfile


def trig(x, start):
    return sum((-1)**i*x**(2*i+start)/factorial(2*i+start) for i in range(12))


def tangents():
    def atan(y):
        return sum((-1)**i*Fraction(1, (2*i+1)*y**(2*i+1)) for i in range(16))
    low = Fraction(3141592653589793, 10**15)
    high = low+Fraction(1, 10**15)
    a = 16*atan(5)-4*atan(239)
    assert low < a-Fraction(4, 33*239**33)
    assert a+Fraction(16, 33*5**33) < high
    assert 215888603272 < low*2**36 < high*2**36 < 215888603273
    assert 12*2**36 < low*262489065822
    assert 3*10**9 > high**2*303963550
    for j in range(481):
        t = low*j/1440
        u = high*j/1440
        a = trig(t, 1)/(trig(t, 0)+t**24/factorial(24))
        b = (trig(u, 1)+u**25/factorial(25))/trig(u, 0)
        yield int(a*2**26), -int(-(b*2**26)//1)


def prove(q, f):
    M = 10**12
    K = 140000000
    def Q(h):
        return q[16*h]

    # The upper concave function lies between q[i]-2 and q[i].
    def slack(h, lo, hi):
        # t in [lo/16,hi/16] degrees. h in whole degrees.
        i = 16*h
        assert 0 <= lo <= hi <= 16*90
        if lo <= i <= hi:
            return 0
        j = hi if hi<i else lo
        sign = -1 if hi<i else 1
        return max(0, q[i]-2-q[j]+abs(i-j)*(q[i+sign]-2-q[i]))

    def G(k):
        assert k>=1
        if k<=4:
            return k*q[1440//k]
        # Concavity at 3 and 4 for the perspective k Q(90/k).
        return (k-3)*G(4)-(k-4)*(G(3)-6)

    def cost(d):
        return (6-d)*G(2)+(d-4)*G(3)

    print('G(2), G(3)', G(2), G(3), 'in trillionths')
    assert G(3) > G(2)+K
    for d in range(2,29):
        for l in range(1,d):
            r = d-l
            s = cost(d)-G(l)-G(r)
            if 2 <= l <= 3 and 2 <= r <= 3:
                assert s==0
                # A gap at most ten degrees on the l side.
                h=90//l
                s+=slack(h,0,160)
                s+=(l-1)*slack(h,1280//(l-1),1440)
            assert s >= (d-4+4*(d//2))*K, (d,l,s)

    # Work in eighth-degree bins. Ignore gains outside the table.
    a_data=[slack(45,2*i,2*i+2) for i in range(80,8*80)]
    b_data=[]
    for j in range(80,8*70):
        b=slack(30,2*j,2*j+2)
        b_data.append((b,b+2*slack(30,719-j,720-j)))

    @lru_cache(None)
    def lower(aa,bb,bonus):
        sb=[b[int(bonus)]//bb for b in b_data]
        result=M
        for i,z in enumerate(a_data,80):
            sa=z//aa
            if sa>=result:
                continue
            row=f[min(i,480)]
            result=min(result,sa+min((1000*row[j] if j<480 else 0)+u
                                     for j,u in enumerate(sb,80)))
        return result

    # Check the cost independently at one basis.
    for d in combinations_with_replacement((4,5,6),3):
        if d==(6,6,6):
            continue
        ratios=[]
        for r in product(*(range(1,i//2+1) for i in d)):
            paid=0
            for i,j,k in permutations(range(3)):
                a,b=6-d[i],d[j]-4
                if a*b:
                    paid += a*b*lower(r[i]*b,r[j]*a,d[k]==6)
            need=sum(Fraction(h-4,t) for h,t in zip(d,r))
            assert paid>=K*need,(d,r,paid,need)
            if need:
                ratios.append(paid//need)
        if ratios:
            print(d,'at least',min(ratios))

    # Unrestricted 28-ray case, via the unsplit circle.
    assert 28*5*q[16*36]+2*(6*Q(30)-5*(Q(36)-2))<3*M
    print('28 rays',28*5*Q(36)+2*(6*Q(30)-5*(Q(36)-2)))
    value=29*cost(5)+3*(G(3)-G(2))-32*K
    print('29 rays covered without a (6,6,6) basis', value)
    assert value<3*M


def run(check=prove):
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as work:
        def compute(name, arg, data=""):
            executable = Path(work)/name
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                            here/(name+".cpp"), "-o", executable], check=True)
            out = subprocess.check_output([executable, str(arg)], input=data, text=True)
            return [list(map(int, row.split())) for row in out.splitlines()]

        t = "".join(f"{a} {b}\n" for a,b in tangents())
        q = compute("loss_arcs", 11)
        assert [i for i,v in q] == list(range(1441))
        f = compute("restore_leaf", 2048, t)
        assert len(f) == 481 and all(len(row) == 481 for row in f)
        check([v for i,v in q], f)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
