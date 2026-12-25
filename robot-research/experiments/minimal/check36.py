# independent check, no numpy: moving36.txt is uncolourable and no ray can be left out
from itertools import combinations as C
V=[tuple(map(float,l.split())) for l in open('moving36.txt')];n=len(V);O=lambda a,b:abs(sum(x*y for x,y in zip(V[a],V[b])))<1e-9
E=[e for e in C(range(n),2) if O(*e)];N=[{b for e in E for b in e if v in e and b!=v} for v in range(n)];T=[t for t in C(range(n),3) if all(O(*p) for p in C(t,2))]
def col(al):
    Q=[t for t in T if set(t)<=al]
    def go(on,off):
        b=None
        for t in Q:
            if on&set(t): continue
            f=[x for x in t if x not in off]
            if not f: return False
            if b is None or len(f)<len(b): b=f
        if b is None: return True
        return any(go(on|{x},off|N[x]) for x in b)
    return go(frozenset(),frozenset())
A=set(range(n));print(n,'rays',len(E),'pairs',len(T),'bases; colourable',col(A),'; rays whose removal makes it colourable',sum(col(A-{v}) for v in A))
