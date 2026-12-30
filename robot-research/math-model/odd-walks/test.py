"""Controls on all ray axes and two old LP solutions. Python 3 standard library."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
from math import pi, tan, sqrt
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[2] / "experiments"

def graph(s):
    bits = iter(int(c) for x in s[1:] for c in format(ord(x)-63, '06b'))
    n = ord(s[0])-63
    return n, {(a,b) for b in range(n) for a in range(b) if next(bits)}

def solutions():
    info = json.loads((root/'interval-test/linear-solution.json').read_text())
    n, E = graph(info['g6'])
    yield 'round 38', n, E, {(i,j):F(info['c'][f'{i},{j}']) for i,j in combinations(range(n),2)}
    txt = (root/'ring-of-five/counterexample.txt').read_text().splitlines()
    n, E = graph(txt[1].split()[1])
    C = {q:F(0) if q in E else F(1,2) for q in combinations(range(n),2)}
    for value, row in enumerate(txt[5:7]):
        for a,b in re.findall(r'(\d+)-(\d+)',row):
            C[int(a), int(b)] = F(value)
    yield 'round 39', n, E, C

def real(name):
    lines = (root/'local-minimality'/(name+'.txt')).read_text().splitlines()
    assert int(lines[0]) == 2
    V = [list(map(int,l.split())) for l in lines[1:] if l.strip()]
    def dot(i,j):
        a,b = V[i],V[j]
        return (sum(a[k]*b[k]+2*a[k+1]*b[k+1] for k in (0,2,4)),
                sum(a[k+1]*b[k]+a[k]*b[k+1] for k in (0,2,4)))
    C = {}
    n = len(V)
    for i,j in combinations(range(n),2):
        u,v = dot(i,j)
        a,b = dot(i,i)
        c,d = dot(j,j)
        x = F(u*u+2*v*v, a*c+2*b*d)
        if 2*u*v != x*(a*d+b*c):
            x = ((u+sqrt(2)*v)**2)/((a+sqrt(2)*b)*(c+sqrt(2)*d))
        C[i,j] = x
    return name,n,{k for k in C if C[k]==0},C

def contradiction(n,E,pairs):
    # Positive i is 2*i, negative i is 2*i+1.
    A = [[] for _ in range(2*n)]
    for a,b in sorted(E):
        A[2*a].append(2*b+1)
        A[2*b].append(2*a+1)
    for a,b in pairs:
        A[2*a+1].append(2*b)
        A[2*b+1].append(2*a)
    def path(v):
        queue = deque([v])
        prev = {v:None}
        while queue:
            u = queue.popleft()
            if u == v^1:
                out = []
                while u != v:
                    out.append(u)
                    u = prev[u]
                return out[::-1]
            for w in A[u]:
                if w not in prev:
                    queue.append(w)
                    prev[w] = u
    best = None
    for v in range(0,2*n,2):
        p,q = path(v),path(v+1)
        if p and q and (not best or len(p)+len(q) < sum(map(len,best))):
            best = p,q
    return best

def check(name,n,E,C):
    T = [t for t in combinations(range(n),3) if all(e in E for e in combinations(t,2))]
    minima, slacks = [],[]
    for v in range(n):
        X = [C[tuple(sorted((v,i)))] if i!=v else F(1) for i in range(n)]
        assert all(abs(sum(X[i] for i in t)-1)<1e-10 for t in T)
        assert all(X[a]+X[b]<=1+1e-10 for a,b in E)
        pairs = {}
        for t in T:
            u = min(t,key=X.__getitem__)
            a,b = sorted(set(t)-{u})
            pairs[a,b] = X[u]
        minima.append(sum(pairs.values()))
        p,q = contradiction(n,E,pairs)
        W = p+q
        edge = lambda a,b: tuple(sorted((a//2,b//2)))
        cnt = Counter(edge(a,b) for a,b in zip(W,W[1:]+W[:1]) if a%2)
        assert max(cnt.values()) <= 2
        loss = sum(m*pairs[k] for k,m in cnt.items())
        assert abs(2*loss - sum(1-X[a//2]-X[b//2] for a,b in zip(W,W[1:]+W[:1]))) < 1e-10
        r,s = map(len,(p,q))
        assert r%2 and s%2
        bound = sum(k*tan(pi/(2*k))**2 for k in (r,s))/2
        slacks.append(float(loss)-bound)
    print(name,n,'rays',len(T),'bases, min M',min(minima),'zero rows',minima.count(0),
          'violated walks',sum(x < -1e-8 for x in slacks),'min margin',round(min(slacks),7))
    return slacks

if __name__ == '__main__':
    for name in ('ck31','peres33'):
        assert min(check(*real(name))) >= -1e-8
    for solution in solutions():
        check(*solution)
