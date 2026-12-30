"""Geodetic splitting tests for rational squared-cosine rows. Standard Python 3."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import runpy, json

P = Path(__file__).resolve().parents[1]
def same_class(x,y):
    t = x/y
    return isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator

def fails(X,edges):
    """Discard poles. A horizontal or zero-slack edge has real doubled phase."""
    classes = []
    labels = {}
    for i,j in sorted(edges):
        x,y=X[i],X[j]
        assert 0<=x<=1 and 0<=y<=1 and x+y<=1
        if max(x,y)==1:continue
        if x*y==0 or x+y==1:
            labels[i,j]=None
        else:
            t=(1-x-y)/(x*y)
            d=next((k for k in classes if same_class(k,t)),None)
            if d is None:
                classes.append(t)
                d=t
            labels[i,j]=(d,t)
    pair=False
    for d in classes:
        comp=list(range(len(X)))
        for (i,j),q in labels.items():
            if q is None or q[0]!=d:
                a,b=comp[i],comp[j]
                if a!=b:comp=[a if v==b else v for v in comp]
        pairs={}
        for (i,j),q in labels.items():
            if q is None or q[0]!=d:continue
            u,v=sorted([comp[i],comp[j]])
            if u==v:return 'single'
            t=q[1]
            r=pairs.setdefault((u,v),t)
            if t!=r and t*r!=1:pair=True
    return 'pair' if pair else 'passes'

def inputs():
    old=runpy.run_path(str(P/'odd-walks/test.py'))
    yield old['real']('ck31')
    yield from old['solutions']()
    old=runpy.run_path(str(P/'whole-graphs/check.py'))
    for f in sorted((P/'whole-graphs').glob('*.cert')):
        J=json.loads(f.read_text())
        A=old['graph'](J['g6'],J['removed'])
        n=len(A)
        C={(i,j):Q(J['point'][old['num'](i,j)],J['denominator']) for i,j in combinations(range(n),2)}
        yield f.stem,n,{(i,j)for i,j in C if j in A[i]},C

if __name__=='__main__':
    for name,n,E,C in inputs():
        assert all(isinstance(t,Q)for t in C.values())
        ans=[]
        for v in range(n):
            X=[C[min(i,v),max(i,v)] if v!=i else Q(1)for i in range(n)]
            ans.append(fails(X,E))
        print(name,n,*(ans.count(k)for k in ('single','pair','passes')))
        if name=='ck31':assert set(ans)=={'passes'}
