#!/usr/bin/env python3
"""Independent algebraic refutation.  Every vertex with >=2 placed neighbours: primitive part of a cross product; with exactly one placed
neighbour u (which itself has a placed neighbour c, so c is orthogonal to u): v = q*c + u x c (v is not parallel to c, or v=c-parallel excluded).
Output per graph: PROVED how | OPEN ..."""
import sys,itertools,subprocess,random,time
import sympy
from sympy import ZZ
R=sympy.ring(['x0','x1','x2','x3','x4','x5'],ZZ)[0];G=R.gens;O=R.one;N=R.zero
cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dt=lambda a,b:a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def prim(v):
    g=N
    for c in v: g=c if g==N else (g if c==N else g.gcd(c))
    return (g,v) if g==N else (g,tuple(c.exquo(g) for c in v))
def order(n,adj,base,rnd):
    done=list(base);par=0;st=[]
    while len(done)<n:
        ks=[(len(adj[v]&set(done)),len(adj[v]),rnd.random(),v) for v in range(n) if v not in done]
        two=[k for k in ks if k[0]>=2]
        if two: v=max(two)[3];st.append((v,2))
        else:
            one=[k for k in ks if k[0]==1]
            if not one: return None
            # lookahead: number of vertices that become determined
            def gain(v):
                D=set(done)|{v};c=0;ch=True
                while ch:
                    ch=False
                    for w in range(n):
                        if w not in D and len(adj[w]&D)>=2: D.add(w);c+=1;ch=True
                return c
            v=max(one,key=lambda k:(gain(k[3]),k[2]))[3];st.append((v,1));par+=1
        done.append(v)
    return par,st
def irr(f):
    return [ (g if g.LC>0 else -g) for g,e in f.factor_list()[1]]
def build(n,adj,base,st):
    vec=dict(zip(base,((O,N,N),(N,O,N),(N,N,O))));done=list(base);eq=[];k=0
    for v,t in st:
        p=[u for u in done if u in adj[v]]
        if t==2:
            g,w=prim(cr(vec[p[0]],vec[p[1]]))
            if g==N: return 'parallel-forced',None,None,None
            vec[v]=w
            for u in p[2:]: eq.append(dt(w,vec[u]))
        else:
            u=p[0];c=next(w for w in done if w in adj[u]);x=cr(vec[u],vec[c])
            vec[v]=prim(tuple(G[k]*vec[c][i]+x[i] for i in range(3)))[1];k+=1
        done.append(v)
    nz=set();wv=set()
    for a,b in itertools.combinations(range(n),2):
        g,w=prim(cr(vec[a],vec[b]))
        if g==N: return 'parallel-forced',None,None,None
        for f in irr(g) if not g.is_ground else []: nz.add(f)
        if not any(x.is_ground and x!=N for x in w): wv.add(w)
    E=[]
    for f in eq:
        if f==N: continue
        r=O
        if not f.is_ground:
            for g in irr(f):
                if g not in nz: r=r*g
        if r==O: return 'nonzero-equation',None,None,None
        E.append(r)
    return None,E,nz,wv
s_=lambda f:str(f.as_expr()).replace('**','^')
import re,z3
Z=[z3.Real('x%d'%i) for i in range(6)]
def tz(t): return eval(re.sub(r'(?<![\w])(\d+)/(\d+)',r'z3.Q(\1,\2)',t.replace('^','**')),{'z3':z3,**{'x%d'%i:Z[i] for i in range(6)}})
def realempty(polys,nz,wv,ms):
    s=z3.Solver();s.set('timeout',ms)
    for p in polys:s.add(tz(p)==0)
    for f in nz:s.add(tz(s_(f))!=0)
    for w in wv:s.add(z3.Or([tz(s_(c))!=0 for c in w if c!=N]))
    return str(s.check())
def sing(E,nz,T):
    scr='LIB "primdec.lib"; LIB "elim.lib"; ring r=0,(x0,x1,x2,x3,x4,x5),dp; option(redSB); ideal I=%s; I=std(I);\n'%','.join(map(s_,E))
    scr+='ideal J=x0; proc st(ideal I, poly f){return(std(sat_with_exp(I,ideal(f))[1]));}\n'
    scr+='print("GB0"); print(dim(I));\n'
    for f in sorted(nz,key=lambda f:(max(map(sum,f.monoms())),len(f))): scr+='if(dim(I)>=0){I=st(I,%s);}\n'%s_(f)
    scr+='print("SAT"); print(dim(I)); if(dim(I)>=0){list L=minAssGTZ(I); int i; for(i=1;i<=size(L);i++){print("PRIME"); short=0; print(string(std(L[i])));}} print("END"); quit;\n'
    try:o=subprocess.run(['Singular','-q'],input=scr,capture_output=True,text=True,timeout=T).stdout
    except subprocess.TimeoutExpired:return None
    return o
def go(line,T=30,tries=3):
    w=line.split();n=int(w[0]);E=[tuple(map(int,e.split('-'))) for e in w[2:]];adj=[set() for _ in range(n)]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    if any(len(adj[a]&adj[b])>1 for a in range(n) for b in range(a)): return 'PROVED 4-cycle'
    rnd=random.Random(1);tri=[t for t in itertools.combinations(range(n),3) if t[1] in adj[t[0]] and t[2] in adj[t[0]]&adj[t[1]]]
    if not tri:return 'OPEN no triangle'
    C=[]
    for t in tri:
        for _ in range(2):
            r=order(n,adj,t,rnd)
            if r:C.append((r[0],rnd.random(),t,r[1]))
    if not C:return 'OPEN disconnected'
    C.sort();msg=[]
    for par,_,t,st in C[:tries]:
        why,eq,nz,wv=build(n,adj,t,st)
        if why:return 'PROVED %s par=%d'%(why,par)
        if not eq: msg.append('noeq');continue
        o=sing(eq,nz,T)
        if o is None:msg.append('timeout');continue
        if '?' in o or 'END' not in o:msg.append('singerr '+o[:200].replace('\n',' '));continue
        L=[x for x in o.split('\n') if 'redefining' not in x]
        d0=L[L.index('GB0')+1];d=L[L.index('SAT')+1]
        if d.strip()=='-1':return 'PROVED complex par=%d (%s)'%(par,'gb' if d0.strip()=='-1' else 'sat')
        ps=[L[i+1] for i,x in enumerate(L) if x=='PRIME'];res=[]
        for p in ps:
            q=p.split(',');one=None
            for g in sorted(q,key=len):
                if realempty([g],[],[],2000)=='unsat':one=g;break
            if one:res.append('pos:'+one[:60]);continue
            r=realempty(q,[],[],3000)
            if r!='unsat':r=realempty(q,nz,wv,15000)
            res.append(r)
        if all(r=='unsat' or r.startswith('pos') for r in res):return 'PROVED real par=%d primes=%d %s'%(par,len(ps),res)
        msg.append('primes %s'%res)
    return 'OPEN '+' || '.join(msg)
if __name__=='__main__':
    T=int(sys.argv[1]) if len(sys.argv)>1 else 30
    for i,l in enumerate(sys.stdin):
        t=time.time()
        try:r=go(l,T)
        except Exception as e:r='ERROR %r'%e
        print(i+1,r,'t=%.1f'%(time.time()-t),flush=True)
