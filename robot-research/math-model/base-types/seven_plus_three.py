"""056bp24. Extend all eleven bases of 056bp23 by any three further bases."""
from collections import Counter
from itertools import combinations,product
from complete_seven import BASES,V,edges,geometry,support,poles,bases_with_two_marks


def palette():
    old,extra=geometry()
    E=edges()
    choices=[set(c) for c in product(*BASES)
             if not any(q in E for q in combinations(c,2))]
    valid=[c for c in choices if all(c.intersection(t) for t in extra)]
    assert (len(choices),len(valid))==(51,24)
    return old,valid


def shapes(old,P,own):
    forms=set(bases_with_two_marks(old,P))
    for t in P:
        u=(own[t],) if t in own else ()
        forms.add(tuple(sorted((t,u,u))))
    E=edges()
    for n in range(4):
        for t in combinations(V,n):
            if not any(q in E for q in combinations(t,2)):
                forms.add(((),)*(3-n)+tuple((i,) for i in t))
    return sorted(forms)


def rows():
    old,valid=palette()
    whole=(1<<len(valid))-1
    P=poles(old)
    own={support(old,t):i for i,t in enumerate(old)}
    sets=[(),*((i,) for i in V),*P]
    ok={t:sum(1<<j for j,c in enumerate(valid) if c.isdisjoint(t)) for t in sets}
    assert min(m.bit_count() for m in ok.values())==4
    for t in shapes(old,P,own):
        x=[ok[v] for v in t]
        dead=whole^(x[0]|x[1]|x[2])
        single=[0 if t[i] in own else x[i]&~(x[(i+1)%3]|x[(i+2)%3])
                for i in range(3)]
        forced=single[0]|single[1]|single[2]
        price=2*dead.bit_count()+forced.bit_count()
        yield t,dead,forced,single,price


def verify():
    data=list(rows())
    assert len(data)==1877
    assert max(q[-1] for q in data)==13
    high=sorted((q for q in data if q[-1]>=5),key=lambda q:-q[-1])
    pivots=[(q,m) for q in data for m in q[3] if q[4]+m.bit_count()>=16]
    assert len(high)==1317 and len(pivots)==111
    counts=Counter()
    for ((_,d,u,_,cost),m) in pivots:
        combined=cost+m.bit_count()
        assert combined<=24
        for i,(_,e,v,_,b) in enumerate(high):
            if combined+2*b<42:
                break
            base=d|e|m|(u&v)
            either=u|v
            for j in range(i,len(high)):
                _,f,w,_,c=high[j]
                if combined+b+c<42:
                    break
                covered=base|f|(either&w)
                counts[covered.bit_count()]+=1
    print(len(data),len(high),len(pivots),sum(counts.values()),max(counts))
    assert sum(counts.values())==1044912 and max(counts)==20


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
