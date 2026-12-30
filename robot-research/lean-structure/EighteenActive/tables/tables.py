# cases.json -> Certs1.lean ... Certs12.lean.  Called by make-tables.sh:  tables.py CERT CASES OUT JOBS
# With TABLES_LOG=1 the setting, length and time of every certificate go to stderr.
#   CERT: the compiled cert.cpp;  CASES: cases.json;  OUT: the folder of the Lean files;  JOBS: processes at a time
# Labels as in Cert.lean and Witness.lean: rays 0-16, normals 17.., 29 = p, extra vectors 30, 31.  A row of right angles is a bit mask.
import json,os,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
P0=29   # the label of p
def base(c):
    k=c['k'];g=c['g'];v=len(g)-1
    m=[0]*32
    lab=lambda i: P0 if i==v else i
    for i in range(len(g)):
        for j in range(len(g)):
            if g[i]>>j&1: m[lab(i)]|=1<<lab(j)
    for i in range(k): assert m[17+i]==(1<<2*i|1<<2*i+1|1<<P0),(i,m[17+i])
    return m
def join(m,i,j): m[i]|=1<<j; m[j]|=1<<i
def horiz(m,k,s,a):
    join(m,s,a);join(m,s,P0)
    return 17+a//2 if a<2*k else s
def pair(m,k,s,b,d):
    if d<2*k: assert b==d-1 and b%2==0; return 17+b//2
    join(m,b,d);join(m,s,b);join(m,s,d);join(m,s,P0); return s
def queries(c):
    k=c['k'];S=c['S'];P=[tuple(p) for p in c['P']];M=base(c)
    tri=[(a,b,d) for a in range(17) for b in range(a) for d in range(b) if M[a]>>b&1 and M[a]>>d&1 and M[b]>>d&1]
    Q=[]
    for b in range(2*k,17):
        for d in range(b+1,17):
            if (b,d) in P or any(b in t and d in t for t in tri): continue
            m=M[:];pair(m,k,30,b,d);Q.append((('n',b,d),m))
    out=[p for p in P if p[0] not in S and p[1] not in S]
    for a in S:
        for b in S:
            if a<b:
                m=M[:];join(m,a,b);Q.append((('1',a,b),m))
                m=M[:];x=horiz(m,k,30,a);y=horiz(m,k,31,b);join(m,x,y);Q.append((('2',a,b),m))
        for p in out:
            m=M[:];x=pair(m,k,30,*p);join(m,x,a);Q.append((('3',a,p),m))
    for i,p in enumerate(out):
        for q in out[i+1:]:
            if set(p)&set(q): continue
            m=M[:];x=pair(m,k,30,*p);y=pair(m,k,31,*q);join(m,x,y);Q.append((('4',p,q),m))
    return M,Q
ONE=1<<23
def values(m,C):
    # replay: put the value of each new bound into its step; same rules as Cert.lean
    E=lambda i,j:m[i]>>j&1
    F=[];S=[];out=[]
    def hi(r,i,j):
        if r==0: return 0 if E(i,j) else ONE
        f=F[-r]; assert f[2] and {f[0],f[1]}=={i,j}; return f[3]
    def lo(r,i,j):
        if r==0: return 0
        f=F[-r]; assert not f[2] and {f[0],f[1]}=={i,j}; return f[3]
    sub=lambda x,y:max(x-y,0)
    for t in map(int,C):
        op=t%16;a,b,c,d=(t>>4+5*i&31 for i in range(4));r,s,v=(t>>24&4095,t>>36&4095,t>>48)
        if op==0:
            assert hi(r,a,b)<lo(s,a,b); out.append(t); F=S.pop() if S else None; continue
        if op==8:
            S.append(F+[(a,b,False,v)]);F=F+[(a,b,True,v)];out.append(t);continue
        assert v==0
        if op==1: g=(d,a,True,sub(sub(ONE,lo(r,d,b)),lo(s,d,c)))
        if op==2: g=(d,a,False,sub(sub(ONE,hi(r,d,b)),hi(s,d,c)))
        if op==3: g=(d,a,True,sub(ONE,lo(r,d,b)))
        if op==4: g=(a,d,True,-(-sub(ONE,lo(r,a,c))*sub(ONE,lo(s,b,d))//ONE))
        if op==5: g=(a,d,False,sub(ONE,hi(r,a,c))*sub(ONE,hi(s,b,d))//ONE)
        if op==6: g=(a,c,False,sub(ONE,-(-hi(r,a,d)*ONE//(ONE-hi(s,b,d)))))
        if op==7: g=(a,c,True,sub(ONE,lo(r,a,d)*ONE//(ONE-lo(s,b,d))))
        F=F+[g];out.append(t+(g[3]<<48))
    assert F is None and not S
    return list(map(str,out))
def order(C):
    # in every split the shorter half first (step 9 instead of 8 when that is the second), so that few cases stay open
    sys.setrecursionlimit(1000000)
    C=list(map(int,C)); n=len(C); end=[0]*n; mid=[0]*n; st=[]
    # end[i]: end of the part that closes the case open at step i
    e=0
    i=n-1; stack=[]
    for i in reversed(range(n)):
        op=C[i]%16
        if op==0: stack.append(i+1)
        elif op==8: mid[i]=stack.pop(); stack.append(stack.pop())
        end[i]=stack[-1]
    out=[];todo=[(0,n)]
    while todo:
        a,b=todo.pop()
        while a<b:
            if C[a]%16==8:
                m=mid[a]
                if m-a-1<=b-m: out.append(C[a]);todo.append((m,b));a,b=a+1,m
                else: out.append(C[a]+1);todo.append((a+1,m));a=m
            else: out.append(C[a]);a+=1
    assert len(out)==n
    return list(map(str,out))
def states(C):
    # the state (F, S) as numbers after each step, F with 40 bits for a bound as in Cert.lean
    F=0;S=();st=[(0,())]
    push=lambda F,i,j,up,c:(F<<40)+((i+32*j+1024*up)<<24)+c
    for t in map(int,C):
        op=t%16;a,b,c,d=(t>>4+5*i&31 for i in range(4));v=t>>48
        if op==0: F,S=(S[-1],S[:-1]) if S else (None,())
        elif op==8: S=S+(push(F,a,b,False,v),);F=push(F,a,b,True,v)
        elif op==9: S=S+(push(F,a,b,True,v),);F=push(F,a,b,False,v)
        elif op<=3: F=push(F,d,a,op!=2,v)
        elif op<=5: F=push(F,a,d,op==4,v)
        else: F=push(F,a,c,op==7,v)
        st.append((F,S))
    return st
LONG=4000   # steps in one theorem
def fs(S): return '{'+', '.join(map(str,S))+'}'
cert,casefile,folder,jobs=sys.argv[1:]
cases=json.load(open(casefile)); QS=[]; todo={}
line=lambda m:' '.join(map(str,[32]+m))
for c in cases:
    M,Q=queries(c); rows=[m&((1<<17)-1) for m in M[:17]]
    # a pair in a triangle needs no certificate (Witness.lean: the third ray would be horizontal)
    Q=[q for q in Q if not (q[0][0]=='n' and any(rows[q[0][1]]>>e&1 and rows[q[0][2]]>>e&1 for e in range(17)))]
    QS.append((M,rows,Q))
    for (t,a,b),m in Q: todo.setdefault(line(m),f'case {len(QS)-1}, test {t} for {a} and {b}')
def search(k):
    t0=time.time(); p=subprocess.run([cert],input=k,capture_output=True,text=True)
    y=p.stdout.split()
    if os.environ.get('TABLES_LOG'): print(y[:2],todo[k],'%.0f s'%(time.time()-t0),file=sys.stderr,flush=True)
    return y if p.returncode==0 and y and y[0]!='FAIL' else None
D={};failed=[]
print(len(cases),'cases,',len(todo),'certificates to find',flush=True)
with ThreadPoolExecutor(int(jobs)) as ex:
    for n,(k,y) in enumerate(zip(todo,ex.map(search,todo)),1):
        if y is None: failed.append(todo[k])
        else:
            assert int(y[1])==len(y)-2; D[k]=y[2:]
        if n%200==0: print(n,'done',flush=True)
if failed: sys.exit('NO CERTIFICATE FOUND, nothing written:\n  '+'\n  '.join(failed))
T=[];tot=0;longest=0;used=0
for i,(c,(M,rows,Q)) in enumerate(zip(cases,QS)):
    big=sum(x<<32*j for j,x in enumerate(M))
    L={t:[] for t in 'n1234'}
    for (t,a,b),m in Q:
        k=line(m)
        L[t].append((sum(x<<32*y for y,x in enumerate(m)),order(values(m,D[k])))); used+=1; tot+=len(D[k]); longest=max(longest,len(D[k]))
    P='['+', '.join(f'({a}, {b})' for a,b in c['P'])+']'
    pk=lambda x:'['+', '.join(str(sum(int(t)<<96*j for j,t in enumerate(x[u:u+60]))) for u in range(0,len(x),60))+']'
    names=dict(zip('n1234',['need0 (graph17 %d) %s'%(i,P),'need1 (graph17 %d)'%i,'need2 (graph17 %d)'%i,'need3 (graph17 %d) %s'%(i,P),'need4 (graph17 %d) %s'%(i,P)]))
    txt=''
    li=lambda x:'['+', '.join(map(str,x))+']'
    for j,t in enumerate('n1234'):
        # groups: short certificates together, up to LONG steps; long ones alone, in parts
        gr=[];cur=[];n=0
        for m,C in L[t]:
            if len(C)>LONG: gr.append(cur);gr.append([(m,C)]);cur=[];n=0;continue
            if n+len(C)>LONG: gr.append(cur);cur=[];n=0
            cur.append((m,C));n+=len(C)
        gr=[x for x in gr+[cur] if x]
        if not gr: gr=[[]]
        for u,x in enumerate(gr):
            nm=f'w{i}_{j}_{u}'
            if len(x)==1 and len(x[0][1])>LONG:
                m,C=x[0];st=states(C);cuts=[0]
                while len(C)-cuts[-1]>LONG:
                    lo=cuts[-1]
                    cuts.append(min(range(lo+LONG*3//4,min(lo+LONG,len(C)-50)),key=lambda z:st[z][0].bit_length()+sum(y.bit_length() for y in st[z][1])))
                cuts.append(len(C))
                for w in reversed(range(len(cuts)-1)):
                    F,S=st[cuts[w]]; S=li(reversed(S)); part=pk(C[cuts[w]:cuts[w+1]])
                    if w==len(cuts)-2: txt+=f'theorem {nm}_{w} : Dead {m} {F} {S} :=\n  dead_run (C := steps {part}) (by decide +kernel)\n\n'
                    else: txt+=f'theorem {nm}_{w} : Dead {m} {F} {S} :=\n  dead_part (C := steps {part}) {nm}_{w+1} (by decide +kernel)\n\n'
                txt+=f'theorem {nm} : Ref [{m}] := ref_one {nm}_0\n\n'
            else:
                txt+=f'theorem {nm} : Ref {li(m for m,_ in x)} :=\n  ref_run (Cs := ['+',\n    '.join(pk(C) for _,C in x)+']) (by decide +kernel)\n\n'
        e=f'w{i}_{j}_{len(gr)-1}'
        for u in reversed(range(len(gr)-1)): e=f'w{i}_{j}_{u}.append ({e})'
        txt+=f'theorem w{i}_{j} : Ref ({names[t]} {big}) :=\n  ref_list ({e}) (by decide +kernel)\n\n'
    T.append(txt+f"theorem w{i} (z : ℕ → E) (p : E) (h : Placement17 (graph17 {i}) z p) :\n    Selection (fun i : Fin 17 => z i) p {{i | (i : ℕ) ∈ (graph17 {i}).chosen}} :=\n  selection_of (P := {P}) (M := {big}) (by decide +kernel) (by decide +kernel)\n    w{i}_0 w{i}_1 w{i}_2 w{i}_3 w{i}_4 h\n")
# twelve files of about the same size, whole cases only
N=12; size=sum(map(len,T)); part=[[] for _ in range(N)]; done=0
for t in T: part[min(N-1,int((done+len(t)/2)*N/size))].append(t); done+=len(t)
for f in range(N):
    with open(os.path.join(folder,f'Certs{f+1}.lean'),'w',encoding='utf-8',newline='\n') as o:
        o.write("import EighteenActive.Graphs\nimport EighteenActive.Witness\n\n/-! Written by tables/make-tables.sh from tables/cases.json: the certificates of the interval tests. -/\n\nopen TriangleRules\n\nnamespace EighteenActive\n\n"+'\n'.join(part[f])+"\nend EighteenActive\n")
print(used,'certificates written,',tot,'steps, the longest',longest)
