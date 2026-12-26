"""Reads the graphs back from the generated Lean files with a separate parser and compares them, up to isomorphism
(own backtracking) or literally, with the candidate files of the runs."""
import re,glob,os
from collections import Counter
H=os.path.expanduser('~/')
def g6(s):
    s=s.strip(); n=ord(s[0])-63; b=''.join(format(ord(c)-63,'06b') for c in s[1:]); k=0; E=[]
    for j in range(n):
        for i in range(j):
            if b[k]=='1': E.append((i,j))
            k+=1
    return n,frozenset(E)
def main():
    lean=[]
    for f in sorted(glob.glob('Sines/Data/*.lean')):
        for nm,n,e in re.findall(r'^def (c\d+_\d+) : Graph := ⟨(\d+), \[(.*?)\]⟩',open(f).read(),re.M):
            lean.append((nm,int(n),frozenset(tuple(sorted(map(int,p))) for p in re.findall(r'\((\d+),(\d+)\)',e))))
    print('lean',len(lean),Counter(n for _,n,_ in lean))
    def adjl(n,E):
        N=[set() for _ in range(n)]
        for a,b in E: N[a].add(b); N[b].add(a)
        return N
    def colours(N):
        c=[len(x) for x in N]
        for _ in range(6): c=[hash((c[v],tuple(sorted(c[u] for u in N[v])))) for v in range(len(N))]
        return c
    def canon(n,E): N=adjl(n,E); c=colours(N); return hash(tuple(sorted(c))),(N,c)
    def iso(G,K):       # exact: extends a partial map that keeps edges and non-edges
        (N,c),(M,d)=G,K; n=len(N)
        order=[]; left=set(range(n))
        while left:
            v=max(left,key=lambda v:(sum(u in N[v] for u in order),-c.count(c[v]))); order.append(v); left.remove(v)
        f={}
        def go(i):
            if i==n: return True
            v=order[i]
            for w in range(n):
                if d[w]==c[v] and w not in f.values() and all((u in N[v])==(f[u] in M[w]) for u in order[:i]):
                    f[v]=w
                    if go(i+1): return True
                    del f[v]
            return False
        return go(0)
    D=H+'scm/ks/robot-research/data/'
    runs={25:[D+'order25/candidates.g6'],26:[D+'order26/candidates.g6',D+'order26/candidates-sparse-part.g6'],27:[H+'ks-results/order27/cand/final.g6',D+'order27/candidates.g6']}
    idx={}
    for nm,n,E in lean: h,G=canon(n,E); idx.setdefault(h,[]).append((nm,G))
    for o,fs in runs.items():
        for f in fs:
            hit=set(); miss=0; tot=0; lit=0; L={(n,E) for _,n,E in lean}
            for l in open(f):
                if not l.strip(): continue
                tot+=1; n,E=g6(l.split()[0]); lit+=(n,E) in L; h,G=canon(n,E)
                m=[nm for nm,H2 in idx.get(h,[]) if iso(G,H2)]
                if m: hit.update(m)
                else: miss+=1
            print(o,f.split('/')[-1],'lines',tot,'missing in Lean',miss,'literal',lit,'distinct Lean graphs hit',len(hit))
if __name__=='__main__': main()
