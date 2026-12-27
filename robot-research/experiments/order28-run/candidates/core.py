# core.py GRAPH6 : deletes vertices, then edges, as long as the sign test still refutes the graph; prints "CORE graph6", or "SAT" if the sign test cannot refute it
import sys,re,random,subprocess,os,time
H=os.path.expanduser("~/ks-results/"); g=sys.argv[1]; random.seed(g); T0=time.time()
def dec(g):
    n=ord(g[0])-63; b=[(ord(x)-63)>>k&1 for x in g[1:] for k in range(5,-1,-1)]; i=0; E=set()
    for v in range(1,n):
        for u in range(v):
            if b[i]: E.add((u,v))
            i+=1
    return n,E
def enc(E):
    V=sorted({x for e in E for x in e}); m={v:i for i,v in enumerate(V)}; n=len(V); S={tuple(sorted((m[a],m[b]))) for a,b in E}; b=[int((u,v) in S) for v in range(1,n) for u in range(v)]; b+=[0]*(-len(b)%6)
    return chr(63+n)+''.join(chr(63+sum(b[i+k]<<(5-k) for k in range(6))) for i in range(0,len(b),6))
def unsat(Es):
    r=subprocess.run([H+'order27/bin/signtest'],input='\n'.join(map(enc,Es))+'\n',capture_output=True,text=True).stdout
    d={int(i):v for v,i in re.findall(r'^(UNSAT|SAT) (\d+) n=',r,re.M)}; return [d.get(i)=='UNSAT' for i in range(len(Es))]
def prune(E):      # rays with fewer than 2 partners cannot matter
    while 1:
        d={}
        for e in E:
            for x in e: d[x]=d.get(x,0)+1
        F={e for e in E if d[e[0]]>1 and d[e[1]]>1}
        if F==E: return E
        E=F
n,E=dec(g)
if not unsat([E])[0]: print('SAT'); sys.exit()
V=list({x for e in E for x in e}); random.shuffle(V)
for v in V:
    F=prune({e for e in E if v not in e})
    if F and F!=E and unsat([F])[0]: E=F
if time.time()-T0<60:
    for e in random.sample(sorted(E),len(E)):
        if e in E:
            F=prune(E-{e})
            if F and unsat([F])[0]: E=F
        if time.time()-T0>80: break
assert unsat([E])[0]; print('CORE',enc(E))
