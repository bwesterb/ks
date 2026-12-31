// 056bp42. The first array of bounds is for nonanchors,
// the second for anchors. Index k counts available D rays
// with at least k old supporters.
#include "outside_graphs.hpp"
#include <cstdlib>

int adjAnchors,maxDM,anchDegree,haveTri;
int slots[2][12];

long long types(int n,const set<G>& graphs) {
 m U=bit(n)-1;
 long long cnt=0;
 for(const auto& g:graphs) {
    vector<pair<int,int>> E;
    m T=0,one=0,none=0;
    for(int i=0;i<n;i++){
       if(popcount(g[i])<=1)one|=bit(i);
       if(!g[i])none|=bit(i);
       each(j,g[i]&(bit(i)-1)){
           if(g[i]&g[j])T|=bit(i)|bit(j);
           else E.emplace_back(i,j);
       }
    }
    if(popcount(none)>slots[1][3])continue;
    assert(E.size()<31);
    set<G> seen;
    for(m L=0;L<bit(E.size());++L){
       m D=one,active=0;
       G h{};
       each(k,L){
           auto [a,b]=E[k];h[a]|=bit(b);h[b]|=bit(a);
           active|=bit(a)|bit(b);
       }
       each(i,active)if(popcount(h[i])>=2)D|=bit(i);
       m req=U&~(active|T),opt=T|active;
       if(!slots[1][3])opt&=~active;
       for(m v=opt;;v=(v-1)&opt){
           m A=req|v;
           bool yes=true;
           each(i,A)if(!adjAnchors&&(g[i]&A))yes=false;
           int used[2][12]{};
           if(yes)each(i,D|A){
               m r=g[i]&(D|A);
               // Minimum three total neighbours, and one
               // old supporter per mixed edge plus two per anchor.
               int b=A>>i&1,need=max(3-popcount(g[i]),2*b+popcount(h[i]));
               assert(2<=need&&need<=11);
               for(int k=2;k<=need;k++)if(++used[b][k]>slots[b][k])yes=false;
               if(popcount(r)>maxDM||popcount(r&A)>anchDegree)yes=false;
               if(!haveTri)each(j,r)if(r&g[j])yes=false;
               if(!yes)break;
           }
           if(yes&&seen.insert(Key2{g,h,A,n}.get()).second){
               ++cnt;
               cout<<n;for(int i=0;i<n;i++)cout<<' '<<g[i];
               for(int i=0;i<n;i++)cout<<' '<<h[i];
               cout<<' '<<A<<'\n';
           }
           if(!v)break;
       }
    }
 }
 return cnt;
}
int main(int argc,char** argv){
    assert(argc==24);
    int cap=atoi(argv[1]);
    adjAnchors=atoi(argv[2]);
    maxDM=atoi(argv[3]);
    anchDegree=atoi(argv[4]);
    haveTri=atoi(argv[5]);
    for(int b=0;b<=1;b++)for(int k=2;k<=10;k++)slots[b][k]=atoi(argv[6+9*b+k-2]);
    generate(cap,types);
}
