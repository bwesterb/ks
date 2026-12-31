"""049zzm. Exact integer examples and orthogonality-graph comparison."""
from itertools import combinations
from pathlib import Path
import lzma

HERE = Path(__file__).resolve().parent


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def geometry(X):
    assert all(dot(x,x) for x in X)
    assert all(dot(x,y)**2 < dot(x,x)*dot(y,y)
               for x,y in combinations(X,2))
    g = {1 << i: sum(1 << j for j,y in enumerate(X) if not dot(x,y))
         for i,x in enumerate(X)}
    bases = [a|b|c for a,b,c in combinations(g,3)
             if g[a]&b and g[b]&c and g[c]&a]
    return g,bases


def ks(g,bases,deleted=0):
    def visit(selected,banned):
        items = [b&~banned for b in active if not b&selected]
        return not items or any(visit(selected|v,banned|g[v])
                                for v in bits(min(items,key=int.bit_count)))
    active = [b for b in bases if not b&deleted]
    return visit(0,deleted)


def proper(g,s):
    def visit(left,classes):
        if not left:
            return True
        x=min(bits(left),key=lambda u:
              (sum(not g[u]&a for a in classes),-g[u].bit_count()))
        for i,a in enumerate(classes):
            if not g[x]&a and visit(left^x,classes[:i]+(a|x,)+classes[i+1:]):
                return True
            if not a:
                break
        return False
    return visit(s,(0,0,0))


def encoded(g):
    n=len(g)
    seq=[int(bool(g[1<<i] & (1<<j))) for i in range(n) for j in range(i)]
    seq += [0]*((-len(seq))%6)
    return bytes([n+63]+[63+sum(b<<(5-k) for k,b in enumerate(seq[j:j+6]))
                        for j in range(0,len(seq),6)])


def witnesses():
    for line in (HERE/"critical_witnesses.txt").read_text().splitlines():
        if not line:
            continue
        number,*v=map(int,line.split())
        assert len(v)%3==0
        yield number,list(zip(v[::3],v[1::3],v[2::3]))


PARTS = {
    3365: (928375833297,3467252075562),
    14734: (14108304102036,3483345071403),
    19899: (9186981783666,6204771684748),
}


def main():
    with lzma.open(HERE.parent/"valuations/real46.g6.xz") as f:
        lines=f.read().splitlines()
    for k,X in witnesses():
        g,b=geometry(X)
        assert encoded(g)==lines[k-1]
        assert not ks(g,b) and all(ks(g,b,x) for x in g)
        print(k,len(g),len(b))
        s=sum(g)
        if k==798:
            assert all(not proper(g,s^x) for x in g)
            for i,j in combinations((0,1,12),2):
                assert proper(g,s^(1<<i)^(1<<j))
        if k in PARTS:
            a,d=PARTS[k]
            assert not a&d and not (a|d)&~s
            for t in (a,d):
                assert not proper(g,t) and all(proper(g,t^x) for x in bits(t))
            print("  critical sets",a.bit_count(),d.bit_count())


if __name__=="__main__":
    main()
