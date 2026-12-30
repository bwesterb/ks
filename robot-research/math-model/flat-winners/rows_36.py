"""Generate the inputs for check_37.cpp 36. Standard Python 3."""
from collections import Counter
from math import comb
from check_upper import A,B,check_prices,candidates
from check_centres import profiles

allowed=('2223','2233','2333','2334','3333','3334','3344')

def rows():
    excess=profiles(36)
    for c,w,l,n in candidates(36):
        tag=''.join(str(t//10) for t in c)
        if tag not in allowed or (tag,n[0]) not in excess:
            continue
        # The 026e charge already includes one deficient wing per four.
        deficiency=sum(max(0,2-t//10) for t in w+l)
        if (deficiency-tag.count('4'))*(A-B)>excess[tag,n[0]]:
            continue

        # A k=5 private ray has only k<=2 private extra neighbours.
        # Distinct such rays use disjoint sets of pairs of neighbours.
        low_w=sum(t//10+t%10+1<=2 for t in w)
        low_l=sum(t//10+t%10<=2 for t in l)
        high_w=[t//10-t%10 for t in w if t//10+t%10+1==5]
        high_l=[t//10-t%10 for t in l if t//10+t%10==5]
        if sum(comb(d,2) for d in high_w+high_l)>comb(low_w+low_l,2):
            continue
        if any(d>low_w+min(low_l,3) for d in high_w):
            continue
        if any(d>low_w+min(low_l,2) for d in high_l):
            continue
        yield tag,c,w,l,n

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_prices()
    data=sorted(rows(),key=lambda z:z[0])
    assert Counter(row[0] for row in data)=={
        '2223':980,'2233':293,'2333':153,'3333':2}
    for _,c,w,l,n in data:
        print(*c,*w,*l,*n)
