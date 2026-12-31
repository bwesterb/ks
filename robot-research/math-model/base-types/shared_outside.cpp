// 056bp40. Mark outside graphs for the given old-ray statistics.
#include "outside_graphs.hpp"
#include <cstdlib>

// Bound on the number of large anchors (support size four) is 0 or 1.
int S3,NS3,adjAnchors,maxDM,anchDegree,haveTri,largeAnchor;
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
    if(popcount(none)>S3)continue;
    assert(E.size()<31);
    set<G> seen;
    for(m L=0;L<bit(E.size());++L){
       m D=one,active=0,s3=0;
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
       if(!ok||popcount(s3)>NS3)continue;
       m req=U&~(active|T),opt=T|active;
       if(!S3)opt&=~active;
       for(m v=opt;;v=(v-1)&opt){
           m A=req|v;
           bool yes=true;
           // Isolates and anchors touching mixed edges need at
           // least three old supporters. At two mixed edges an
           // anchor already needs four.
           if(popcount(A&(none|active))>S3)yes=false;
           int big=0;
           each(i,A)if(popcount(h[i])>=2)++big;
           if(big>largeAnchor)yes=false;
           each(i,A){
               if(!adjAnchors&&(g[i]&A))yes=false;
               if(popcount(h[i])+2>3+largeAnchor)yes=false;
           }
           if(yes)each(i,D|A){
               m r=g[i]&(D|A);
               if(popcount(r)>maxDM||popcount(r&A)>anchDegree)yes=false;
               if(!haveTri)each(j,r)if(r&g[j])yes=false;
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
    assert(argc==9);
    int cap=atoi(argv[1]);
    S3=atoi(argv[2]);
    NS3=atoi(argv[3]);
    adjAnchors=atoi(argv[4]);
    maxDM=atoi(argv[5]);
    anchDegree=atoi(argv[6]);
    haveTri=atoi(argv[7]);
    largeAnchor=atoi(argv[8]);
    assert(cap>=1&&cap<=10&&largeAnchor>=0&&largeAnchor<=1);
    generate(cap,types);
}
