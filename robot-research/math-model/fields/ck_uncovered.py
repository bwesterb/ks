"""Test a generated position of the sole unsupported outsider in 049o."""
from collections import defaultdict, Counter
from itertools import combinations as pairs
from functools import lru_cache
import sys
import contextlib, io
from pathlib import Path
import os
import subprocess
import tempfile

with contextlib.redirect_stdout(io.StringIO()):
    import ck_projection as c
from ck_projection import P,V,support,frames,G,dot,field_cross,rational

RP={rational(x) for x in P}
D={rational(x) for x in support}
def right(d,x,y):
    a,b=x
    v,w=y
    return dot(a,v)+d*dot(b,w)==0 and dot(a,w)+dot(b,v)==0

def rotate(d,t):
    def r(a):
        return (-a[1],a[0],a[2])
    return c.field_norm(d,(r(t[0]),r(t[1])))

def standard(d,t):
    def all4():
        u=t
        for j in range(4):
            yield tuple(sorted(u))
            u={rotate(d,x)for x in u}
    return min(all4())

def unsup(d,x):
    return not any(right(d,x,p)for p in RP)

@lru_cache(maxsize=None)
def wings(d,x):
    U={field_cross(d,x,p) for p in RP}-RP
    return {tuple(sorted((x,y,z)))for y,z in pairs(U,2) if right(d,y,z)}

def reduce(A):
    B=[]
    index=defaultdict(list)
    for d,T in sorted(A,key=lambda a:(len(a[1]),a[0],a[1])):
        x,=[x for x in T if unsup(d,x)]
        if any(R<=set(T)for R in index[d,x]):continue
        B.append((d,T))
        U=set(T)
        for i in range(4):
            index[d,x].append(U)
            U={rotate(d,u)for u in U}
            x=rotate(d,x)
    return B

def write_output(A,stream):
    CC=Counter()
    for d in sorted({d for d,T in A}):
        f=sorted(frames[1]|frames[d])
        print(d,len(f),len(G),file=stream)
        for x in sorted(P):print(*x,file=stream)
        for t in f+sorted(G):
            for u,v in t:print(*u,*v,file=stream)
        for x in sorted(set(V)-P):print(*x,file=stream)
        W=[t for e,t in A if e==d]
        print(len(W),file=stream)
        for t in W:
            x,=[z for z in t if unsup(d,z)]
            b=[r for r in wings(d,x) if not set(r)<=set(t)]
            CC[len(t),len(b)]+=1
            print(len(t),file=stream)
            for u,v in t:print(*u,*v,file=stream)
            print(len(b),file=stream)
            for r in b:
                for u,v in r:print(*u,*v,file=stream)
    return CC

def family():
    seeds=set()
    for x in D:
        seeds.add((1,standard(1,{x}),True))
        for p in RP:
            y=field_cross(1,x,p)
            if y in RP or y in D:continue
            seeds.add((1,standard(1,{x,y}),True))
    for d,U in frames.items():
        for t in U:seeds.add((d,standard(d,t),d==1))
    A=set()
    for d,T,extra in sorted(seeds):
        for x in T:
            # If x has double support this is already covered by
            # the singleton seed with that label.
            if x in D and len(T)>1:continue
            for z in RP:
                w=field_cross(d,x,z)
                if w in RP:continue
                y=field_cross(d,x,w)
                if unsup(d,y):A.add((d,standard(d,set(T)|{w,y})))
            if extra:
                for p,q in pairs(P,2):
                    if not (dot(p,q) and dot(x[0],p) and dot(x[0],q)):continue
                    for e,(u,y,z) in c.roots(x[0],p,q):
                        if unsup(e,u):A.add((e,standard(e,set(T)|{u,y,z})))
    return reduce(A)

ISOLATES=r"""
        M isolate=mask;
        for(M t:triples)isolate&=~t;
        if(!isolate)return colour(mask,chosen,callback);
        auto complete=[&](M v){
            M a=isolate;
            each(i,v)a&=~adj[i];
            for(M b=a;b;b=(b-1)&a){
               bool ok=true;
               each(i,b)if(adj[i]&b){ok=false;break;}
               if(ok&&callback(v|b))return true;
            }
            return callback(v);
        };
        return colour(mask,chosen,complete);"""

MAIN=r"""int main(){
 int a,b,m,ncase;
 I allcount=0,allnodes=0,allprefix=0;
 while(cin>>d>>a>>b){
  read_data(a,b);
  budget=12;bound=24;
  auto old=F;auto oldr=rays;auto oldi=id;
  cin>>ncase;
  for(int j=0;j<ncase;++j){
   F=old;rays=oldr;id=oldi;
   int size;cin>>size;
   Set K;
   for(int i=0;i<size;++i){R x;x.a.read();x.b.read();K.push_back(index_of(x));}
   sort(K.begin(),K.end());
   int w;cin>>w;
   for(int u=0;u<w;++u){
    Set T;
    for(int i=0;i<3;++i){R x;x.a.read();x.b.read();T.push_back(index_of(x));}
    sort(T.begin(),T.end());F.push_back(T);
   }
   if(j%10==0)cerr<<"running "<<d<<" "<<j<<" "<<allprefix<<endl;
   frames(K,0);
   ++allprefix;
   if(allprefix%50==0)cerr<<"prefixes "<<allprefix<<" d "<<d<<" j "<<j<<endl;
  }
  assert(nfound==0 && cin);
  I records=accumulate(configs,configs+13,I(0));
  I num=accumulate(nodes,nodes+13,I(0));
  cerr<<"field "<<d<<" cases "<<ncase<<" starts "<<records<<" nodes "<<num<<"\n";
  allcount+=records;allnodes+=num;
 }
 cerr<<"total cases "<<allprefix<<" starts "<<allcount<<" nodes "<<allnodes<<endl;
}
"""


def source():
    s=Path(__file__).with_name('ck_projection.cpp').read_text().split('int main(){')[0]
    def change(a,b):
        nonlocal s
        assert s.count(a)==1
        s=s.replace(a,b)
    # Work in the union of the rational and d parts.
    change('assert(x.b.zero()==(d==1));','assert(d!=1||x.b.zero());')
    change('if(d==1){each(i,chosen&POLES)','{each(i,chosen&POLES)')
    change('(a>=i||d!=1)','a>=i')
    change('assert(d==1||!rays[i].b.zero());','')
    # A required ray used to pin down x might be in no known basis.
    change('        return colour(mask,chosen,callback);',ISOLATES)
    return s+'\n'+MAIN+'\n'


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if sys.argv[1:]==['--source']:
        print(source(),end='')
        return
    with tempfile.TemporaryDirectory() as t:
        work=Path(t)
        (work/'test.cpp').write_text(source())
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native',
                        '-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',
                        work/'test.cpp','-o',work/'test'],check=True)
        A=family()
        with (work/'data').open('w')as f:
            print(write_output(A,f),flush=True)
        with (work/'data').open()as f:
            subprocess.run([work/'test'],stdin=f,check=True)


if __name__=='__main__':
    main()
