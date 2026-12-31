"""056bp25. Support triples and the palette of the eleven old bases."""
from collections import Counter
import sys
from complete_seven import BASES,V,edges,poles,support
from seven_plus_three import palette,shapes


def rotation():
    p=(4,3,5,16,15,17,10,11,9,13,12,14,6,8,7,0,1,2,19,20,18)
    assert sorted(p)==list(V)
    assert all(p[p[p[i]]]==i for i in V)
    image=lambda z:tuple(sorted(p[i] for i in z))
    assert {image(b) for b in BASES}==set(BASES)
    assert {image(t) for t in edges()}==edges()
    return lambda t:tuple(sorted(image(s) for s in t))


def main():
    old,valid=palette()
    P=poles(old)
    own={support(old,t):i for i,t in enumerate(old)}
    forms=shapes(old,P,own)
    rot=rotation()
    def canon(t):
        return min(t,rot(t),rot(rot(t)))

    def count(t):
        return sum(s in own for s in t)

    assert Counter(map(count,forms))=={0:1704,1:153,2:9,3:11}
    forms=[t for t in forms if count(t)<3]
    assert set(map(rot,forms))==set(forms)
    choices={s:sum(1<<j for j,c in enumerate(valid) if c.isdisjoint(s))
             for t in forms for s in t}
    def rank(t):
        return (count(t)==0,sum(choices[s].bit_count() for s in t),canon(t))

    forms.sort(key=rank)
    def mask(s):
        return sum(1<<j for j in s)

    neighbours=[set(support(old,p)) for p in old]
    starts={}
    print(len(forms))
    for j,t in enumerate(forms):
        c=canon(t)
        line=[starts.setdefault(c,j),int(t==c)]
        for s in t:
            banned=set().union(*(neighbours[i] for i in s))
            line.extend([choices[s],1<<own[s] if s in own else 0,mask(s),mask(banned)])
        print(*line)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
