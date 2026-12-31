# Called by make-tables.sh:  tables.py SEARCH LIB OUT JOBS
#   SEARCH: the compiled search.cpp;  LIB: the folder AlmostAllContacts (read: Statement.lean, SevenList.lean);  OUT: folder for the results;  JOBS: 1 or 2
# Writes Seven1.lean ..., Eighth1.lean ..., Ninth1.lean.  Stops with an error when a count is not the expected one.
import os,re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
from complements import certificate,plain
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
sys.setrecursionlimit(100000)
SEARCH,LIB,OUT,JOBS=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4])
# name: bases, roots, modules
WANT={'Seven':(7,109,14),'Eighth':(8,261,5),'Ninth':(9,37,1)}
# what the searches print
LINES={'Eighth':'patterns 9 nodes 6122 open 1 rules 32451 signs 8932 steps 335639 logs 12152 steps 1084095',
  'Ninth':'patterns 1 nodes 810 open 0 rules 4365 signs 1124 steps 52796 logs 2234 steps 280685',
  'Seven':'fives 108 roots 108 nodes 28001 known 19 of 19 leaves 54 old 11568 open 2 rules 187488 signs 47314 steps 1494507 logs 28669 steps 1785461'}
def need(ok,s):
    if not ok: sys.exit('tables.py: '+s)
S=lambda i,j:3*(9*i+j)      # place of the pair i, j in the number of a table
def text(t,n): return ''.join('-' if i==j else '?123.'.replace('123','012')[t>>S(i,j)&7] for i in range(n) for j in range(n))

# ---- the two inputs, read from the hand-written files
def inputs():
    s=open(LIB+'/SevenList.lean',encoding='utf-8').read()
    a=s[s.index('def sev :'):s.index('def sevC')]; b=s[s.index('def sevC'):s.index('theorem sevC_ok')]
    nine=[text(int(x),7) for x in re.findall(r'\b\d{30,}\b',a)]
    rows=re.findall(r'^  \[?(\(.*\))[,\]]$',b,re.M); ten=[text(int(re.match(r'\((\d+)',r).group(1)),7) for r in rows]
    need((len(nine),len(ten))==(9,10),'the list in SevenList.lean does not have 9 + 10 tables')
    need([certificate(p) for p in ten]==rows,'the ten certificates in SevenList.lean are not those of complements.py')
    s=open(LIB+'/Statement.lean',encoding='utf-8').read(); m=s[s.index('def shown8'):s.index('def Shown8')]
    d=re.findall(r'\b\d\b',m[m.index('!['):]); need(len(d)>=64,'shown8 in Statement.lean'); d=d[:64]
    return nine,ten,''.join('-' if k%9==0 else '.' if d[k]=='3' else d[k] for k in range(64))

# ---- trees
def parse(s):
    tok=s.replace('(',' ( ').replace(')',' ) ').split(); p=0
    def go():
        nonlocal p
        if tok[p]=='z': p+=1; return ['z']
        k=tok[p+1]; p+=2
        if k=='x': p+=1; return ['c',None]
        if k=='c': p+=2; return ['c',int(tok[p-2],16)]
        if k in 'rf': p+=4; i=int(tok[p-4]); return ['r','root' if k=='r' else 'known',i,int(tok[p-3],16),int(tok[p-2],16)]
        i,j=int(tok[p]),int(tok[p+1]); p+=2; c=[go() for _ in range(9)]; p+=1; return ['n',i,j]+c
    return go()
def kid(t,i,j,o): return t|(o//3+1)<<S(i,j)|(o%3+1)<<S(j,i)
def fill(t,T,n):            # leaves that the search left open: exact arithmetic
    k=0
    if T[0]=='c' and T[1] is None: T[1]=plain(text(t,n),n); k=1
    if T[0]=='n':
        for o in range(9): k+=fill(kid(t,T[1],T[2],o),T[3+o],n)
    return k
def weight(T):              # about the milliseconds in the kernel
    if T[0]=='z': return 0
    if T[0]=='c': return 0.3 if T[1]&3>1 else 1+0.55*(T[1]>>2&255)
    if T[0]=='r': return 8
    return 2+sum(map(weight,T[3:]))
def show(T,num):
    if T[0]=='z': return 'z'
    if T[0]=='c': return '(c %d)'%T[1]
    if T[0]=='r': return '(r %d %d %d)'%(num(T),T[3],T[4])
    return '(n %d %d %s)'%(T[1],T[2],' '.join(show(c,num) for c in T[3:]))

HEAD='''import AlmostAllContacts.%s

/-! Made by tables/make-tables.sh: search trees with certificates, checked by the kernel. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option linter.all false

namespace AlmostAllContacts.%s
open Tree

'''
FIRST='''def N : ℕ := %d
def H : ℕ := %d
abbrev X := %s
theorem cls : Cls N X := %s
theorem N9 : N ≤ 9 := by decide
abbrev AllBad (H : ℕ) (L : List ℕ) : Prop := ∀ R ∈ L, Bad X N H R
theorem AllBad.cons {H : ℕ} {L : List ℕ} (h : AllBad H L) {a : ℕ} (ha : Bad X N H a) : AllBad H (a :: L) := fun R hR => by
  rcases List.mem_cons.1 hR with rfl | hR
  · exact ha
  · exact h R hR
def L0 : List ℕ := %s
theorem L0_good %s
abbrev AllP (L : List (ℕ × ℕ)) : Prop := ∀ q ∈ L, Bad X N q.1 q.2
theorem AllP.cons {L : List (ℕ × ℕ)} (h : AllP L) {a b : ℕ} (hb : Bad X N a b) : AllP ((a, b) :: L) := fun q hq => by
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hb
  · exact h q hq
def P0 : List (ℕ × ℕ) := []
theorem P0_good : AllP P0 := fun R h => absurd h (by simp [P0])

'''
CH=1200.0       # weight of one theorem: a larger one can bring Lean over 4 GB, because the kernel keeps its cache for one theorem
MODULE=90000.0  # weight of one file
def write(name,file):
    n,nroots,nmods=WANT[name]; pre=name=='Seven'; order=sum(i<<4*i for i in range(n))
    roots=[]; filled=0
    for l in open(file):
        k,num,tr=l.split(' ',2); T=parse(tr); num=int(num,16); filled+=fill(num,T,n); roots.append((k,num,T))
    need(len(roots)==nroots,'%s: %d roots, expected %d'%(name,len(roots),nroots))
    miss=lambda t:sum(4<<S(i,j) for i in range(9) for j in range(9) if t>>S(i,j)&7==4)
    mods=[]; cur=[]; cw=0; thms=0
    for ri,(k,num,T) in enumerate(roots):
        # tables excluded before, newest first: the pieces of this tree, then (Seven) the earlier roots and the known list
        main='L%d'%ri if pre else 'L0'; hh='H' if pre else str(miss(num)); pieces=0; out=[]
        lst=lambda c:main if c==0 else 'L%d_%d'%(ri,c)
        def emit(t,T,nm):
            nonlocal thms
            c=pieces
            def ref(T):
                if T[1]=='piece': return c-1-T[2]
                if T[1]=='root': return c+ri-1-T[2]
                return c+ri+T[2]
            out.append('def T%s : Tree := %s\ntheorem B%s : Bad X N %s %d := chk_sound cls N9 %s_good T%s _ (by decide +kernel)\n'%(nm,show(T,ref),nm,hh,t,lst(c),nm)); thms+=1
        def cut(t,T):       # cuts off pieces; returns the weight that stays
            nonlocal pieces
            if T[0]!='n': return weight(T)
            w=2
            for o in range(9):
                w0=cut(kid(t,T[1],T[2],o),T[3+o]); w+=w0
                if w>CH or w0>CH/2:
                    for ww,q in sorted(((weight(T[3+q]),q) for q in range(o+1) if T[3+q][0]=='n'),reverse=True):
                        if ww<60 or (ww<=CH/2 and w<=CH): break
                        v=kid(t,T[1],T[2],q); c=pieces; nm='%d_%d'%(ri,c+1); emit(v,T[3+q],nm)
                        out.append('def L%s : List ℕ := %d :: %s\ntheorem L%s_good : AllBad %s L%s := %s_good.cons B%s\n'%(nm,v,lst(c),nm,hh,nm,lst(c),nm))
                        pieces+=1; T[3+q]=['r','piece',c,order,0]; w+=8-ww
            return w
        ww=weight(T); cut(num,T)
        if k=='TOP': emit(num,T,'top'); out.append('theorem bad : Bad X N H H := Btop\n')
        else:
            emit(num,T,str(ri))
            if pre: out.append('def L%d : List ℕ := %d :: %s\ntheorem L%d_good : AllBad H L%d := %s_good.cons B%d\n'%(ri+1,num,main,ri+1,ri+1,main,ri))
            else: out.append('def P%d : List (ℕ × ℕ) := (%s, %d) :: P%d\ntheorem P%d_good : AllP P%d := P%d_good.cons B%d\n'%(ri+1,hh,num,ri,ri+1,ri+1,ri,ri))
        cur.append('\n'.join(out)); cw+=ww
        if cw>MODULE: mods.append(cur); cur=[]; cw=0
    if cur: mods.append(cur)
    need(len(mods)==nmods,'%s: %d files, expected %d'%(name,len(mods),nmods))
    for q,m in enumerate(mods):
        with open('%s/%s%d.lean'%(OUT,name,q+1),'w',encoding='utf-8') as f:
            f.write(HEAD%(('SevenList' if pre else 'TreeSound') if q==0 else '%s%d'%(name,q),name))
            if q==0: f.write(FIRST%((n,miss(roots[-1][1]),'SevenList.X','SevenList.cls','SevenList.known',': AllBad H L0 := SevenList.good') if pre else
                (n,0,"Real' N",'cls_real N','[]','{H : ℕ} : AllBad H L0 := fun R h => absurd h (by simp [L0])')))
            f.write('\n'.join(m)+'\nend AlmostAllContacts.%s\n'%name)
    print('%s: %d trees, %d theorems, %d files, %d leaves by exact arithmetic'%(name,len(roots),thms,len(mods),filled),flush=True)

def main():
    nine,ten,shown=inputs()
    def job(name,args,pats):
        p='%s/%s.in'%(OUT,name); q='%s/%s.txt'%(OUT,name); open(p,'w').write('\n'.join(pats)+'\n')
        r=subprocess.run([SEARCH]+args+[p,q],stdout=subprocess.PIPE,text=True); need(r.returncode==0,'the search for %s failed'%name)
        got=r.stdout.strip(); print('%s: %s'%(name,got),flush=True)
        need(got==LINES[name],'%s: expected %s'%(name,LINES[name]))
        write(name,q)
    todo=[('Seven',['seven'],nine+ten),('Ninth',['extend','9'],[shown]),('Eighth',['extend','8'],nine)]
    with ThreadPoolExecutor(JOBS) as ex:
        for f in [ex.submit(job,*j) for j in todo]: f.result()
main()
