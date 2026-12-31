"""Exact polynomial construction for the second pass of 069d."""

from itertools import combinations
from functools import reduce
import sys


def graph(s):
    n=ord(s[0])-63
    g=[set() for _ in range(n)]
    k=0
    for j in range(n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1:
                g[i].add(j)
                g[j].add(i)
            k+=1
    return g

def starts(g,t):
    for a,h in enumerate(g):
        for b in sorted(h):
            left=sorted(h-g[b]-{b})
            for q in combinations(left,t-1):
                for v in sorted(g[b]-h-{a}):
                    if t==2 and b<a:continue
                    known={a,b,*q,v}
                    steps=[]
                    todo=set(range(len(g)))-known
                    while todo:
                        pts=[(i,sorted(g[i]&known))for i in sorted(todo) if len(g[i]&known)>=2]
                        if not pts:break
                        for i,jk in pts:
                            steps.append((i,jk[0],jk[1],sorted(g[i]&known-set(jk[:2]))))
                            known.add(i)
                            todo.remove(i)
                    if not todo:
                        yield (a,b,*q,v),steps

def norm(u,v,x,y):
    a,b,c=u;d,e,f=v
    w=(y*(b*f-c*e),x*(c*d-a*f),x*y*(a*e-b*d))
    q=reduce(lambda r,s:r.gcd(s),w)
    if not q:return None
    return tuple(e//q for e in w)

def dot(u,v,x,y):
    return x*u[0]*v[0]+y*u[1]*v[1]+u[2]*v[2]

def equations(key,steps,ring_data):
    O,I,z,x,y=ring_data
    a,b,u,*extra,v=key
    r={a:(I,O,O),b:(O,I,O),u:(O,I,I),v:(I,O,I)}
    if extra:
        w,=extra
        r[w]=(O,z,I)
        # In a five-ray start the two extra neighbours at a
        # must be nonadjacent. Callers check that condition.
    for i,j,k,m in steps:
        r[i]=norm(r[j],r[k],x,y)
        if r[i] is None:yield I;return
        for l in m:
            p=dot(r[i],r[l],x,y)
            if p: yield p


def second_pass(lines):
    from sympy.polys.rings import ring
    from sympy import ZZ
    R,z,x,y=ring("z,x,y",ZZ)
    counts = {}
    for line in lines:
        tag, s = line.split()
        assert tag in ('0', '6')
        if tag == '0':
            continue
        key, steps = next(starts(graph(s), 2))
        polys = equations(key, steps, (R.zero, R.one, z, x, y))
        a, b = next(polys), next(polys)
        h = a.gcd(b)
        assert len(h) == 1
        counts[str(h)] = counts.get(str(h), 0) + 1
    print(counts)


if __name__ == '__main__':
    second_pass(sys.stdin)
