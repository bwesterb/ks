"""Sharp losses of body-selecting Yu-Oh colourings. See 049z.

Reuse the exact rays and propagation options of yu_completion.cpp.
The --source option prints the expanded checker.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent


def source():
    prefix=(here/"yu_completion.cpp").read_text().split("long long dead[")[0]
    return prefix+r'''
set<pair<Set,M>> checked;
I initial[19];
int bound,limit,best[19];
set<Set> hits,forbidden;

void visit(const Set& K, int nf=0, M skip=0){
  int k=K.size(),rem=bound-k;
  ++nodes[k];
  if(k>=6)for(const auto& P:forbidden)if(incl(P,K))return;
  Graph h(K);
  int t=0;
  for(M a:h.triples)if(!(a&POLES))++t;
  if(t>nf)return;
  assert(t==nf);
  ++configs[k];
  vector<pair<int,M>> live;
  M lost=0;
  each(i,FULL){
     auto early=[&](M c){live.emplace_back(i,c);return true;};
     if(!h.extend(seeds[i],early))lost|=bit(i);
  }
  if(lost&skip)return;
  int L=popcount(lost);
  if(limit){
     if(L>=limit){
         assert(k==bound&&L==limit);
         hits.insert(K);
         return;
     }
  }else if(L>best[k]){
     for(int b=k;b<=bound;++b)best[b]=max(L,best[b]);
  }
  if(!rem)return;
  auto branch=[&](M c,M debt)->bool{
     int r=rem;
     int possible=12-popcount(debt);
     if(limit){
        if(possible<limit)return false;
     }else while(r>0&&best[k+r]>=possible)--r;
     if(!r)return false;
     for(const auto& w:Paths(h,K,c,r).options()){
       assert(!w.empty());
       auto u=join(K,w);
       assert(u.size()==K.size()+w.size());
       // Alternatives are sorted by extra size.
       if(!limit&&best[u.size()]>=possible)break;
       if(u.size()<=9&&!checked.insert({u,debt}).second)continue;
       visit(u,nf,debt);
     }
     return true;
  };
  if(!limit&&!k){
    assert(live.size()==12);
    branch(live[0].second,0);
  }else if(!limit&&k<=4){
    assert(live.size()>=11);
    for(auto [i,c]:live)branch(c,0);
  }else for(auto [i,c]:live)if(!(skip&bit(i))){
     if(!branch(c,skip))break;
     skip|=bit(i);
  }
}

void frames(const Set& K,int i=0){
    ++initial[K.size()];
    checked.clear();
    visit(K,K.size()/3);
    if(K.size()+3>bound)return;
    for(int t=i;t<12;++t){
       auto u=join(K,F[t]);
       assert(u.size()==K.size()+3);
       frames(u,t+1);
    }
}

set<Set> targets(int r){
   set<Set> result;
   for(int a=0;a<3;++a){
      Set both;
      for(int s:{1,-1}){
         Set one;
         for(int t:{-1,0,1}){
           V u={1,2*s,t},v={2,-s,t};
           rotate(u.x,u.x+a,u.x+3);
           rotate(v.x,v.x+a,v.x+3);
           one.push_back(index_of({u,{}}));
           one.push_back(index_of({v,{}}));
         }
         sort(one.begin(),one.end());
         both=join(both,one);
         if(r==6)result.insert(one);
      }
      if(r==12)result.insert(both);
   }
   return result;
}


// For 7,8,9 whole pairs at the empty initial set, count choices
// leaving at most six active pairs.
int minimum[10]={12,12,12,12,12,12,12,12,12,12};
void families(int m=0,int first=0,int repeats=0,M once=0,M twice=0,M thrice=0){
  if(m>=7){
     M u=m==7?once:m==8?twice:thrice;
     minimum[m]=min(minimum[m],popcount(u));
     if(m==9)return;
  }
  for(int j=first;j<13;++j){
     int c=j==first?repeats+1:1;
     if(c>4)continue;
     M v=0;
     each(i,FULL)if(seeds[i]&bit(j))v|=bit(i);
     families(m+1,j,c,once|v,twice|(once&v),thrice|(twice&v));
  }
}

void profile(int size,const int expected[]){
 bound=size;
 limit=0;
 fill_n(initial,19,0);
 fill_n(nodes,19,0);
 fill_n(configs,19,0);
 fill_n(best,19,0);
 frames({});
 cout<<"r initial nodes kept best"<<endl;
 for(int i=0;i<=bound;++i){
    cout<<i<<" "<<initial[i]<<" "<<nodes[i]<<" "<<configs[i]<<" "<<best[i]<<endl;
    assert(best[i]==expected[i]);
 }
}

int main(){
 read_data();
 families();
 assert(minimum[7]==5&&minimum[8]==4&&minimum[9]==3);
 int unrestricted[]={0,0,0,0,1,2,4,4,4,5,6,7,8,8,9,9,10,11};
 profile(17,unrestricted);
 for(bound=6;bound<=12;bound+=6){
   limit=2*bound/3;
   hits.clear();
   frames({});
   assert(hits==targets(bound));
   cout<<"Equality "<<bound<<" "<<hits.size()<<endl;
 }
 forbidden=targets(6);
 int restricted[]={0,0,0,0,1,2,2,2,3,4,4,5,6,6,7,8,8,9,10};
 profile(18,restricted);
}
'''


def main():
    if sys.argv[1:]==["--source"]:
        print(source(),end="")
        return
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        path=base/"losses.cpp"
        path.write_text(source())
        exe=base/"losses"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",path,"-o",exe],check=True)
        data=subprocess.check_output([sys.executable,"-B",here/"yu_completion.py"])
        subprocess.run([exe],input=data,check=True)


if __name__=="__main__":
    main()
