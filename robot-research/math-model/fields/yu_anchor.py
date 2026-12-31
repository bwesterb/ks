"""One unsupported outsider with a finite supported slot. See 049zb."""
from collections import Counter
import subprocess
import sys
import tempfile
from pathlib import Path

import yu_quadrants as q
from yu_quadrants import y,Y

def signed():
    from itertools import permutations, product
    for p,s in product(permutations(range(3)),product([1,-1],repeat=2)):
        yield p,(1,*s)

def image(d,x,p,s):
    return y.field_norm(d,tuple(tuple(c*u[j] for c,j in zip(s,p))for u in x))

def canonical(d,pair):
    return min(tuple(sorted(image(d,u,p,s)for u in pair)) for p,s in signed())

def anchored():
    old={y.rational(v)for v in Y}
    C={y.rational(v)for v in y.C}
    singles={u:d for d in (1,5)for T in y.frames[d]for u in T}
    mates={}
    for x,d in singles.items():
        p,=q.supports(x)
        v=y.field_cross(d,x,y.rational(p))
        mates[v]=d
    singles.update(mates)
    singles.update((u,1) for u in C)
    out={}
    for x,d in singles.items():
        for v in Y:
            w=y.field_cross(d,x,y.rational(v))
            if w in old:continue
            u=y.field_cross(d,x,w)
            if q.supports(u):continue
            pair=canonical(d,(x,w))
            out[d,pair]=('C' if x in C else 'M' if x in mates else 'F')
    return out

here=Path(__file__).resolve().parent


def source():
    prefix=(here/"yu_completion.cpp").read_text().split("long long dead[")[0]
    return prefix+r'''
set<Set> checked;
constexpr int cap=18;
void visit(const Set& K,int nf=1){
  int k=K.size(),rem=cap-k;
  ++nodes[k];
  Graph h(K);
  int t=0;
  for(M a:h.triples)if(!(a&POLES))++t;
  if(t>nf)return;
  assert(t==nf);
  ++configs[k];
  M covered=0;
  bool some=false;
  Options opts;
  for(M s:seeds){
     if(some&&!(s&~covered))continue;
     auto early=[&](M c){
        some=true;
        covered|=s;
        auto w=Paths(h,K,c,rem).options();
        opts.insert(opts.end(),w.begin(),w.end());
        return true;
     };
     h.extend(s,early);
     if(covered==POLES||(rem<=13&&some))break;
  }
  assert(some);
  if(rem>=14)assert(covered==POLES);
  for(const auto& w:opts){
    assert(!w.empty());
    auto u=join(K,w);
    if(u.size()<=9&&!checked.insert(u).second)continue;
    visit(u,nf);
  }
}
void frames(const Set& K,int i=0,int nf=1){
    checked.clear();
    visit(K,nf);
    if(nf==6)return;
    for(int t=i;t<12;++t){
       auto u=join(K,F[t]);
       if(u.size()<=cap)frames(u,t+1,nf+1);
    }
}
int main(){
 read_data();
 int count;cin>>count;assert(count==26);
 for(int base=0;base<count;++base){
   R a,b;
   a.a.read();a.b.read();b.a.read();b.b.read();
   R x;x.a.read();x.b.read();
   assert(cin&&normals(a)&&normals(b)&&!normals(x));
   assert(perp(x,a)&&perp(x,b)&&perp(a,b));
   Set K={index_of(a),index_of(b),index_of(x)};
   sort(K.begin(),K.end());
   frames(K);
 }
 cout<<"nodes "<<accumulate(nodes,nodes+19,0LL)<<endl;
}
'''


def data():
    cases=anchored()
    assert Counter(cases.values())=={"C":3,"F":10,"M":13}
    yield str(len(cases))
    for (d,pair),name in sorted(cases.items()):
        for a,b in (*pair,y.field_cross(d,*pair)):
            yield " ".join(map(str,(*a,*b)))


def main():
    if sys.argv[1:]==["--source"]:
        print(source(),end="")
        return
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        path=base/"anchor.cpp"
        path.write_text(source())
        exe=base/"anchor"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",path,"-o",exe],check=True)
        stream=subprocess.check_output([sys.executable,"-B",here/"yu_completion.py"])
        stream+=("\n".join(data())+"\n").encode()
        subprocess.run([exe],input=stream,check=True)


if __name__=="__main__":
    main()
