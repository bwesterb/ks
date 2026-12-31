// 056bp37. H is the graph g, M is the marked subgraph h, S the set A.
#include "outside_graphs.hpp"

// For each outside graph g, choose the mixed edges h and anchors A.
long long types(int n,const set<G>& graphs) {
 int U=bit(n)-1;
 long long cnt=0;
 for(const auto& g:graphs) {
    if(!g[0]) continue;
    vector<pair<int,int>> E;
    int ts=0;m touched=0,leaf=0;
    for(int i=0;i<n;i++){
       if(popcount(g[i])<2)leaf|=bit(i);
       each(j,g[i]&(bit(i)-1)){
         if(g[i]&g[j]){++ts;touched|=bit(i)|bit(j);}
         else E.emplace_back(i,j);
       }
    }
    ts/=3;
    set<G> seen;
    assert(E.size()<31);
    for(m L=0;L<bit(E.size());++L){
       m D=leaf,active=0,s3=0;
       G h{};
       each(k,L){
           auto [a,b]=E[k];h[a]|=bit(b);h[b]|=bit(a);
           active|=bit(a)|bit(b);
       }

       bool ok=true;
       each(i,active){
           if(popcount(h[i])>=2)D|=bit(i);
           if(popcount(h[i])>=3)s3|=bit(i);
           if(popcount(h[i])>3)ok=false;
       }
       if(!ok||popcount(s3)>3)continue;
       each(i,D){
           if(popcount(g[i]&D)>2||popcount(h[i]&D)>1)ok=false;
           if((s3&bit(i))&&(g[i]&D))ok=false;
       }
       if(!ok)continue;
       m req=U&~(active|touched),opt=touched&~active;
       for(m v=opt;;v=(v-1)&opt){

           m A=req|v;
           if(popcount(A)+popcount(L)+ts>=6){
              bool yes=true;
              each(i,A)if(g[i]&(A|D))yes=false;
              if(yes)for(int i=0;i<n;i++){
                 int k=popcount(g[i]&A);
                 if(k>2||(k==2&&(h[i]||popcount(g[i])<3))){yes=false;break;}
              }
              if(yes){

                 if(seen.insert(Key2{g,h,A,n}.get()).second){
                    ++cnt;
                    cout<<n;for(int i=0;i<n;i++)cout<<' '<<g[i];
                    for(int i=0;i<n;i++)cout<<' '<<h[i];
                    cout<<' '<<A<<'\n';
                 }
              }
           }
           if(!v)break;
       }
    }
  }

 return cnt;
}
int main(){generate(10,types);}
