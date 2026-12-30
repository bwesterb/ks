"""Coarse constants sufficient to formalise 019. Standard Python 3."""
import runpy
from pathlib import Path
exact = runpy.run_path(str(Path(__file__).with_name("check.py")))["shared"]
table = {
    2: [0,32,47,57,63,67,70,72,73,74],
    4: [0,37,63,81,94,105,113,120],
    5: [0,39,67,88,105,118,129],
}

def C(k,m):
    return 100*table[k][m]

def P(n,d):
    assert d>=0
    return 1556*min(2*n,d)+264*max(0,d-2*n)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for k,row in table.items():
        for m,a in enumerate(row):
            assert exact(k,m) <= 100000*a
    results=[]
    for k in (4,5):
        l=11-k
        results.append(max(C(k,m)+P(2*k,s)+P(3*l,l*(l-1)+s+m)
                           for m in range(l+1) for s in [3*(l-m)]))
    results.append(max(C(4,m)+C(2,t)+P(8,s)+P(19,40+s+m-t)
                       for m in range(8) for t in range(10) for s in [3*(7-m)]))
    results.append(max(C(4,m+1)+C(2,t+1)+P(7,s)+P(20,42+s+m-t)
                       for m in range(7) for t in range(7-m) for s in [3*(6-m)-t]))
    print('upper bounds in 1/100000',results)
    assert max(results)<100000
