import sys; sys.path.insert(0,'writeup/figures')  # run from robot-research/
from fig import system,graph,triangles
def col(n,E,force=None):
    N=[0]*n
    for a,b in E:N[a]|=1<<b;N[b]|=1<<a
    M=[sum(1<<v for v in t) for t in triangles(n,sorted((min(e),max(e)) for e in E))]
    def go(on,off):
        best=None
        for m in M:
            if m&on: continue
            f=m&~off
            if not f: return False
            if best is None or f.bit_count()<best.bit_count(): best=f
        if best is None: return True
        for v in range(n):
            if best>>v&1:
                if go(on|1<<v,off|N[v]): return True
                off|=1<<v
        return False
    return go(0,0) if force is None else go(1<<force,N[force])
for s in ('ck31','peres33'):
    V=system(s);E=graph(V);n=len(V); print(s,len(E),'colourable',col(n,E),'pairs whose removal makes it colourable:',sum(col(n,[f for f in E if f!=e]) for e in E))
