"""Rigidity calculations for all arrangements in 057r."""
from itertools import combinations
from pathlib import Path
from nine_fields import K, Poly, strip, reduce_ray
from orders import constraints, quotient, signs
from ten_classes import canonical

PAIRS = [
    (4,6,(23,8),(11,25)), (3,8,(15,16),(4,19)), (3,8,(16,4),(18,19)),
    (4,7,(24,0),(25,24)), (3,4,(6,0),(16,24)), (4,5,(5,3),(11,12)),
    (5,8,(21,26),(10,4)), None, (4,7,(17,15),(25,17))]
POLY = [
    (-1,0,-2,1), (-2,-1,-2,1), (-2,-1,-2,1),
    (-1,0,4,5,1), (-1,-1,2,-1,-1,1), (-1,1,4,5,3,1),
    (-4,1,1), (-1,2,0,-1,1), (-1,-5,-4,0,1)]
PRIME = (3,3,3,2,2,2,3,2,2)
BASES = [range(i,i+3) for i in range(0,27,3)]


def graph(s):
    E = {e for V in BASES for e in combinations(V,2)}
    for i,j in combinations(range(9),2):
        u,v = s[9*i+j],s[9*j+i]
        if u!='.':
            E.add((3*i+int(u),3*j+int(v)))
    assert len(E)==57
    assert {t for t in combinations(range(27),3)
            if set(combinations(t,2))<=E}==set(map(tuple,BASES))
    return E


# Prefer these earlier neighbours when deriving the two polynomial
# equations. For all other choices take the first two neighbours.
PREFERRED = [
    {3:(6,13),23:(13,22),22:(5,17)}, {15:(4,17)},
    {18:(8,20),16:(17,20),19:(3,26)}, {25:(22,26),24:(19,26)},
    {6:(3,7),25:(4,26)}, {11:(23,25),5:(13,22)}, {10:(9,23)}, {},
    {25:(21,26),17:(9,16),7:(3,20)}]


def closure(E,V,case=None):
    V = set(V)
    while len(V)<27:
        old = len(V)
        for i in range(27):
            if i in V:
                continue
            nbrs = [a+b-i for a,b in E if i in (a,b) and a+b-i in V]
            if len(nbrs)>=2:
                V.add(i)
                pair = sorted(nbrs)[:2]
                if case is not None and i in PREFERRED[case]:
                    pair = PREFERRED[case][i]
                    assert set(pair)<=set(nbrs)
                yield (i,*pair)
        assert len(V)>old


def dot(G,u,v):
    return sum(a*b*g for a,b,g in zip(u,v,G))


def normal(I,u,v):
    return tuple((u[i-2]*v[i-1]-u[i-1]*v[i-2])*I[i] for i in range(3))


def seed(s,case,X,Y,U=1,V=1):
    """The metric and two initial frames for x = X/U and y = Y/V."""
    i,j = PAIRS[case][:2]
    p,q = int(s[9*i+j]),int(s[9*j+i])
    z = {3*i+(p+k)%3:tuple(int(t==k) for t in range(3)) for k in range(3)}
    z[3*j+q] = (0,1,1)
    z[3*j+(q+1)%3] = (U,U,-X)
    z[3*j+(q+2)%3] = (-U*V,Y*U,-X*Y)
    G = X*Y*(U+X),X*U*V,U*U*V
    return G,z


def symbolic(case,s,E):
    x,y = Poly({(1,0):1}),Poly({(0,1):1})
    equations = [
        (x-y*y, x**3-x*x*y-x*y**3-y**3),
        (x-1, x*x+x*y*y+x-y**3+y*y+y),
        (x**3*y**3+x*x*y**3+x*x*y-x+y*y+y,
         x**3*y**3+x*x*y**3-x*x*y*y+x*y*y+2*x*y+y*y-1),
        (x*x*y**3-y-1, x*x*y-x*y*y-x*y-x-y-1),
        (x*x-x-y, x**3*y+x**3-2*x*y-x-1),
        (x**3*y+x*x*y-x*x+2*x*y-y*y,
         x**5+x**4-x**3*y-x**3+x*x*y*y+2*x*x*y-2*x*y*y+y**3),
        (x-1,x*y**3+x*y*y-x+y**3+2*y*y-y-1),
        None,
        (x*x-y**3-y*y,x*x-2*x*y-x+y*y)]
    a,b = PAIRS[case][2:]
    G,z = seed(s,case,x,y)
    I = 1,y*(x+1),x*y*(x+1)
    # Only the ancestors of these four endpoints are needed here.
    wanted = set(a+b)
    trace = []
    for i,j,k in reversed(list(closure(E,z,case))):
        if i in wanted:
            trace.append((i,j,k))
            wanted.update((j,k))
    small = [x,y,x+1,y+1]
    for i,j,k in reversed(trace):
        v = normal(I,z[j],z[k])
        z[i] = strip(v,small+[x*y-1])
    for (j,k),p in zip([a,b],equations[case]):
        assert tuple(sorted((j,k))) in E
        h, = strip((dot(G,z[j],z[k]),),small)
        assert h in (p,-p),(case,h,p)


def logs(s,M):
    """An integer quotient check on the first two contacts of class 7."""
    d,E,_ = constraints(s,M)
    assert d==174
    contacts = []
    a = 0
    for i,j in combinations(range(9),2):
        if s[9*i+j]=='.':
            a += 9
        else:
            contacts.extend(range(a,a+4))
            a += 4
    while True:
        Q = quotient(d,E,True)
        assert Q is not None
        added = False
        for i,j in combinations(range(len(contacts)),2):
            h,k = contacts[i],contacts[j]
            u,v = contacts[i^1],contacts[j^1]
            if Q[h]==Q[k] and Q[u]!=Q[v]:
                row = [0]*d
                row[u],row[v] = 1,-1
                E.add(tuple(row))
                added = True
        if not added:
            break
    assert contacts[:8]==list(range(8))
    for u,v,r,t,h,k,p,q in zip(*Q[:8]):
        assert 3*q==v-u and p==q+u and r==k==2*q and h==t==q-2*u
    assert s[1:3]=='00' and s[9]=='0' and s[18]=='0'
    assert [row[0] for row in signs(M[0])]==[0,1,1]
    assert [row[1] for row in signs(M[1])]==[1,1,1]


def geometry(case,s,E):
    K.select(POLY[case],PRIME[case])
    t = K([0,1])
    if case==7:
        G = 1-t,t**3,t**6
        z = {0:(1,0,0),1:(0,1,0),2:(0,0,1),3:(0,1,1),
             7:(t*(1-t),t*(1-t),1)}
    else:
        z = [
            (t*t,t), (1,t), (1,1,1,t),
            ((1+t)**2*(1-t),t,t*t*(1+t+t*t)),
            (t,t*t-t), (t,t,1,(t+1)*(t*t+t+1)),
            (1,t,1,2),None,(t*t*(t+2),t,2*t+1)]
        G,z = seed(s,case,*z[case])
    G = tuple(map(K,G))
    I = tuple(G[i-2]*G[i-1] for i in range(3))
    z = {j:tuple(map(K,v)) for j,v in z.items()}
    for i,j,k in closure(E,z):
        z[i] = reduce_ray(normal(I,z[j],z[k]))
    failed = set()
    for i,j in combinations(range(27),2):
        assert any(normal(I,z[i],z[j]))
        if (not dot(G,z[i],z[j]))!=((i,j) in E):
            failed.add((i,j))
    if case==2:
        assert failed=={(2,15)}
        assert dot(G,z[2],z[15])==K([24,-8])
        return None
    assert not failed
    return G,I,[z[i] for i in range(27)]


def inputs():
    path = Path(__file__).with_name('nine_classes.txt')
    lines = path.read_text().splitlines()
    assert len(lines)==9
    for case,line in enumerate(lines):
        s,rep,*digits = line.split()
        M = tuple(map(int,digits))
        assert canonical(rep,M)[0]==s
        if case==7:
            s = rep
            logs(s,M)
        E = graph(s)
        if case!=7:
            symbolic(case,s,E)
        yield case,s,E


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for c,s,E in inputs():
        geom = geometry(c,s,E)
        print('Class',c,'impossible' if geom is None else 'rigid and realised')
