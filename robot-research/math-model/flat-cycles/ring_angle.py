"""Angular and degree certificates in 066. Python 3, no dependencies."""
from itertools import combinations_with_replacement,groupby,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'base-types'))
import blocked_candidates as b
from enclosures import S, cos, pi, sqrt


def promoted(n=256):
    def row(a,d,upper):
        values=[]
        for i in range(n+1):
            c=a*cos(pi*i/(2*n))/d
            v=c/sqrt(1+c*c)
            values.append(v.hi if upper else v.lo)
        return (values+values[n-1:0:-1])*2

    hi,lo=row(1,1,True),row(1,1,False)
    extra=row(200,219,True)
    base=[max(lo[k],lo[(k+n)%(2*n)]) for k in range(2*n)]*2
    best=0
    for a in range(0,n+1,2):
        floor=[min(u,v) for u,v in zip(base[:2*n],base[a:])]
        pair=[max(u,v) for u,v in zip(hi[:2*n],hi[a:])]
        for j in range(0,2*n,2):
            value=sum(max(0,max(h,z)-q) for h,z,q in zip(pair,extra[j:],floor))
            best=max(best,value)
    sample=-(-best*10**8//(2*n*S))
    error=-(-10**9//(3*n*n))
    print('Promoted centre',sample,error)
    assert sample+error<=4245000


def surviving(line):
    h=list(b.family(29))[line-1]
    keys,codes,o=b.data(h)
    assert o==(line!=8)
    Z=sum(code//10+code%10 for code in codes)
    for E,M,H,D,_,_ in b.allowed(29,h,True):
        if E!=25:continue
        ranges=[]
        for code,group in groupby(codes):
            minimum=int(code//10+code%10<=1)
            ranges.append(combinations_with_replacement(range(minimum,M+1),len(list(group))))
        for parts in product(*ranges):
            m=sum(parts,())
            if sum(m)!=M:continue
            d=50-M
            u=sum(b.price(c,t) for c,t in zip(codes,m))
            r=b.A*d-129284*H+u-b.savings(keys,0,3)[D]-b.UNIT
            v=(25*145450*d-63500*H+17*(u-b.savings(keys,1,3)[D])
               +8*(446582*M+122963*Z)+25*48530*o-25*b.UNIT)
            if r>=0 and v>=0:yield m,H,D,r,v


if __name__=='__main__':
    assert __debug__
    for line in (5,8):
        for row in surviving(line):print(line,row)
    promoted()
