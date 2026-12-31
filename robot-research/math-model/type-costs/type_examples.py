"""Exact examples for the one- and two-terminal table of 057c."""
from itertools import combinations, permutations, product
from pathlib import Path

assert __debug__
ROOT = Path(__file__).resolve().parents[2]


class Q:
    """a+b sqrt(d), with d fixed for one example at a time."""
    d = None

    def __init__(self,a,b=0):
        self.a, self.b = a,b

    def __add__(self,x):
        if isinstance(x,int):
            x = Q(x)
        return Q(self.a+x.a,self.b+x.b)

    __radd__ = __add__

    def __mul__(self,x):
        if isinstance(x,int):
            return Q(self.a*x,self.b*x)
        return Q(self.a*x.a+self.d*self.b*x.b,self.a*x.b+self.b*x.a)

    __rmul__ = __mul__

    def __neg__(self):
        return Q(-self.a,-self.b)

    def __sub__(self,x):
        return self + (-x)

    def __rsub__(self,x):
        return (-self) + x

    def __bool__(self):
        return bool(self.a or self.b)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def extra_frame(a,x):
    b = cross(a,x)
    return [a,b,cross(a,b)]


def graph(X):
    assert all(any(v) for v in X)
    g = [set() for _ in X]
    for i,j in combinations(range(len(X)),2):
        assert any(cross(X[i],X[j]))
        if not dot(X[i],X[j]):
            g[i].add(j)
            g[j].add(i)
    H = [(i,j,k) for i,j,k in combinations(range(len(X)),3)
         if j in g[i] and k in g[i] and k in g[j]]
    return g,H


def exists(g,H,ones,zeros):
    if any(g[x]&ones for x in ones):
        return False

    def visit(selected,blocked):
        choices = [set(t)-blocked for t in H if selected.isdisjoint(t)]
        if not choices:
            return True
        return any(visit(selected|{a},blocked|g[a]) for a in min(choices,key=len))

    return visit(ones,zeros.union(*(g[x] for x in ones)))


def implications(X,given,consequences):
    g,H = graph(X)
    assert exists(g,H,set(given),set())
    for y in consequences:
        assert not exists(g,H,set(given),{y})


def check(name,X,terminals,goal,orth=False,skip=()):
    g,H = graph(X)
    assert set(skip)<=set(H)
    T = [t for t in H if t not in skip]
    V = set(terminals).union(*map(set,T))
    if len(terminals)==2:
        assert (terminals[1] in g[terminals[0]])==orth
    types=[]
    for bits in product('01',repeat=len(terminals)):
        ones = {v for v,b in zip(terminals,bits) if b=='1'}
        if exists(g,T,ones,set(terminals)-ones):
            types.append(''.join(bits))
    assert types==goal.split(), (name,types)
    n,m = len(V),len(T)
    geometric = sum(set(t)<=V for t in H)
    extra = sum(len(g[v]&V) for v in V)//2-3*m
    print(name,goal or 'empty','orth' if orth else '-',n,m,geometric,extra)


def peres():
    Q.d = 2
    signed = set()
    for v in [(1,0,0),(1,1,0),(1,2,0),(1,1,2)]:
        for p in permutations(v):
            for s in product((1,-1),repeat=3):
                w = tuple(x*y for x,y in zip(p,s))
                if next(z for z in w if z)>0:
                    signed.add(w)
    X = [tuple(Q(0,i//2) if abs(i)==2 else i for i in w) for w in sorted(signed)]
    skip = [(0,12,20),(2,4,16),(3,15,17)]
    check('P16',X,[0,1],'')
    check('P13',X,[0,1],'',skip=skip)
    check('P12',X,[0,9],'00',True,skip+[(0,9,31)])
    skip += [(0,3,16),(0,9,31),(0,23,26)]
    check('P10',X,[0],'0',skip=skip)
    check('P10',X,[0,1],'00 01',skip=skip)
    check('P10',X,[0,3],'00 01',True,skip)


def twenty():
    # Coordinates of 051e.
    X = [(1,1,0),(-1,1,3),(1,-1,0),(-1,-1,3),(0,0,1),(1,0,0),
         (-1,1,1),(1,-1,2),(-1,-1,1),(1,1,2),(0,-1,1),(0,1,1),
         (-2,-1,-1),(-2,1,-1),(2,0,-1),(-1,-5,-2),(1,-5,2),
         (3,-3,2),(3,3,2),(0,1,0)]
    check('J20',X,[17,18],'01 10 11')
    implications(X,[17,18],[4])
    Q.d = 65
    a = (Q(13,1),Q(-5,-1),0)
    check('J23',X+extra_frame(a,X[17]),[17,18],'01 10')

    X.append((-2,0,3))
    check('J21',X,[20],'0')
    check('J21',X,[20,0],'00 01')
    check('J21',X,[20,17],'00 01',True)
    X.append((5,-1,-9))
    implications(X,[21],[15,18])
    Q.d = 367
    a = (Q(19,1),Q(-7,-1),Q(8,2))
    check('J25',X+extra_frame(a,X[18]),[20,21],'00')


def orthogonal_xor():
    # Subset of seven-loose-42.txt, using exact coordinates.
    V = [(x,y,z) for x,y,z in product(range(-2,3),repeat=3)
         if x*x+y*y+z*z in {1,2,5,9} and next(i for i in (x,y,z) if i)>0]
    assert len(V)==33
    Q.d = 31
    a = (Q(-4,1),Q(-8,2),5)
    X = [v for i,v in enumerate(V) if i not in (3,12,13,15,16,26,27)]
    check('K29',X+extra_frame(a,V[25]),[0,11],'01 10',True)


def integer():
    path = ROOT/'experiments'/'forced-rays'/'always-1-on-25.txt'
    X = [tuple(map(int,s.split())) for s in path.read_text().splitlines()
         if s.strip() and not s.startswith('#')]
    check('I25',X,[16],'1')
    check('I25',X,[0,16],'01',True)
    check('I25',X,[0,3],'00',True)
    check('I25',X,[8,16],'01 11')
    X += [(1,-1,3),(0,3,-4),(-5,-4,-3),(-5,4,3)]
    implications(X[:26],[25],[9,16])
    check('I29',X,[25,16],'01')
    X += [(0,-3,-1),(10,1,-3)]
    check('I31',X,[16,30],'11')


def gold():
    Q.d = 5
    V = [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,-1,5),(1,0,-1),(-5,1,0),
         (-5,2,-5),(-1,0,-1),(0,1,2),(1,-1,-1),(-1,-1,1),(-2,-1,0),
         (0,-1,-5),(0,-2,5),(1,1,2),(-5,2,5),(5,2,-5),(5,-2,0),
         (5,1,0),(-1,2,-2),(1,-1,-3),(-1,1,-2),(1,0,-3),(-2,-1,1),
         (3,-1,1),(-3,-1,-1),(-1,-2,3),(1,1,-3),(-2,-1,-4),(1,0,2),
         (2,-1,-1),(4,1,-2),(2,0,-1),(-3,0,-1),(2,-2,-1),(6,1,1)]
    X = [(i,Q(0,j),k) for i,j,k in V]
    _,H = graph(X)
    skip = [(1,5,8),(15,22,33)] + [t for t in H if set(t)&{9,14,32,35}]
    check('G32',X,[4,19],'01',skip=skip+[(4,10,36)])
    check('G32',X,[10,19],'01',True,skip+[(4,10,36)])
    check('G33',X,[19,36],'11',skip=skip)


if __name__=='__main__':
    print('example type orth n required geometric extra')
    peres()
    twenty()
    orthogonal_xor()
    integer()
    gold()
