"""Remaining degree rows after 026f. Standard Python 3."""
from collections import Counter, defaultdict
from math import comb
import sys
from check_upper import A, B, check_prices, profiles, match
from check_centres import profiles as centre_profiles

ALLOWED={34:('2333','3333'),35:('2233','2333','3333','3334')}
TOTALS={34:{('2333',0):1065,('2333',1):496,('3333',0):270},
        35:{('2233',0):1317,('2233',1):1269,('2233',2):33,
            ('2333',0):321,('2333',1):276,('3333',0):147,('3334',0):13}}

def low_contacts(w,l):
    low_w=sum(t//10+t%10+1<=2 for t in w)
    low_l=sum(t//10+t%10<=2 for t in l)
    high_w=[t//10-t%10 for t in w if t//10+t%10+1==5]
    high_l=[t//10-t%10 for t in l if t//10+t%10==5]
    return (sum(comb(d,2) for d in high_w+high_l)<=comb(low_w+low_l,2)
            and all(d<=low_w+min(low_l,3) for d in high_w)
            and all(d<=low_w+min(low_l,2) for d in high_l))

def generate(E):
    exc=centre_profiles(E)
    slack=1162-30*E
    assert all(tag.count('4')+excess//(A-B)<=1
               for (tag,_),excess in exc.items() if tag in ALLOWED[E])

    # Precompute each role's profiles once with the whole cost budget.
    # Check the combined cost when both private roles are available.
    def eligible(role):
        for row in profiles(role,slack):
            deficit=sum(max(0,2-t//10) for t in row[0])
            if deficit<=1:
                yield row,deficit
    ls=defaultdict(list)
    for row,h in eligible('L'):
        ls[row[1],row[2]].append((row,h))
    ws=list(eligible('W'))
    for c,mc,qc,left_c,used_c,cp,cc in profiles('C',slack):
        if qc%2 or not match(cc,cc):
            continue
        ncc=qc//2
        tag=''.join(str(t//10) for t in c)
        if tag not in ALLOWED[E] or (tag,ncc) not in exc:
            continue
        deficit=tag.count('4')+exc[tag,ncc]//(A-B)
        for (w,mw,qw,left_w,used_w,wp,wc),hw in ws:
            if hw>deficit or used_c+used_w>12 or qw>6-ncc:
                continue
            if left_c+left_w<slack or tag.count('4')>w.count(11):
                continue
            if any(t%10>sum(y//10+y%10<=7-(t//10+t%10+1) for y in c) for t in set(w)):
                continue
            for (l,ml,ql,left_l,used_l,lp,lc),hl in ls.get((2*E-mc-mw,mc-qc-qw),[]):
                if hw+hl>deficit:
                    continue
                gap=12-used_c-used_w-used_l
                if gap<0 or 5*gap>left_c+left_w+left_l-2*slack:
                    continue
                if not match(wc+lc,cp) or not match(wp+lp,wp+lp) or not low_contacts(w,l):
                    continue
                for nll in range(4):
                    nwl=ml-ql-2*nll
                    if (mw-qw-nwl)%2:
                        continue
                    nww=(mw-qw-nwl)//2
                    if not (0<=nwl<=2*(12-ql) and 0<=nww<=3*(6-ncc)-qw):
                        continue
                    need=sum(max(0,t//10-t%10-2) for t in l if t//10+t%10>=4)
                    if sum(k<=3 for k in wp)<nww+need:
                        continue
                    yield tag,c,w,l,(ncc,qw,ql,nww,nwl,nll)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    E=int(sys.argv[1])
    check_prices()
    data=sorted(generate(E),key=lambda x:x[0])
    assert Counter((row[0],row[4][0]) for row in data)==TOTALS[E]
    for _,c,w,l,n in data:
        print(*c,*w,*l,*n)
