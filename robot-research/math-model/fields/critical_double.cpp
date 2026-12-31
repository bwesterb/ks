#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <ctime>
#include <string>
#include <vector>
#include "../squared_intervals.hpp"
// 049zzn and 049zzo. Search for a minimal failure after every single deletion.
namespace common {
using std::popcount;
using std::countr_zero;
using namespace std;
using m=uint32_t;
using ll=long long;
constexpr m bit(int i){return m(1)<<i;}
#define each(i,x) for(m _##i=(x),i=0;_##i&&(i=countr_zero(_##i),1);_##i&=_##i-1)
// a,b,c are vertices forbidden the respective labels by assigned neighbours.
bool colour(const m* g,m left,m a=0,m b=0,m c=0){
 if(!left)return true;
 m t=left&a&b&c;
 if(t)return false;
 t=left&((a&b)|(b&c)|(a&c));
 if(!t)t=left&(a|b|c);
 if(!t)t=left;
 int i=countr_zero(t);m x=bit(i),h=g[i];
 left^=x;
 return (!(x&a)&&colour(g,left,a|h,b,c))||
        (a&&!(x&b)&&colour(g,left,a,b|h,c))||
        (b&&!(x&c)&&colour(g,left,a,b,c|h));
}
}
namespace d2 {
using namespace common;
struct Outer{
 int k;
 m h[10]{};
 int before[10],deg[10];
 Outer(string f){
  k=(int)f[0]-63;assert(k<=9);int j=0;
  for(int s=1;s<k;s++)for(int t=0;t<s;t++,j++)
    if(((f[1+j/6]-63)>>(5-j%6))&1)h[s]|=bit(t),h[t]|=bit(s);
  for(int i=0;i<k;++i){
    // Interchangeable vertices need only be listed in order of mask index.
    before[i]=-1;deg[i]=popcount(h[i]);
    for(int q=0;q<i;q++)if(!((h[i]^h[q])&~bit(i)&~bit(q)))before[i]=q;
  }
 }
};
vector<Outer>L;
ll rows,nodes,seen,peeled,passed,raw,left;
struct U{
 array<uint64_t,4> v{};
 void add(int i){v[i/64]|=1ull<<(i%64);}
 bool meet(const U&b,const U&c){
    uint64_t t=0;for(int j=0;j<4;j++)t|=v[j]=b.v[j]&c.v[j];
    return t;
 }
};
struct Solve{
 int n,k,N;
 m g[28]{},adj[24]{},full,old;
 m masks[256],nb[256];int num;
 U fit[4][256],req[4];
 U avail[11][11];
 int idx[10];
 // The thirteen-ray symmetries act on the masks in the order-21 run.
 int sym[32][256]{},nSym=0;
 int a[24]{};
 void autos(int l,m taken){
   if(l==n){
      assert(nSym<32);
      for(int q=0;q<num;++q){
         m h=0;
         each(i,masks[q])h|=bit(a[i]);
         int j=int(find(masks,masks+num,h)-masks);
         assert(j<num);sym[nSym][q]=j;
      }
      ++nSym;return;
   }
   each(i,old&~taken){
      if(popcount(g[i])!=popcount(g[l]))continue;
      bool ok=true;
      for(int j=0;j<l;j++)if((g[i]>>a[j]&1)!=(g[l]>>j&1)){ok=false;break;}
      if(ok){a[l]=i;autos(l+1,taken|bit(i));}
   }
 }

 // Enumerate all possible old neighbourhoods, including empty ones.
 void supports(m s,m reach,m next){
   if(N==21&&popcount(s)>2)return;
   assert(num<256);
   int t=num++;
   masks[t]=s;nb[t]=reach;
   for(int a=0;a<4;a++)if(a+popcount(s)>=3)req[a].add(t);
   each(i,next)supports(s|bit(i),reach|g[i],(_i&(_i-1))&adj[i]);
 }
 // Deletion of i removes all its cubic neighbours from any obstruction.
 bool light(){
   m cubic=0;
   for(int i=0;i<N;i++)if(popcount(g[i])==3)cubic|=bit(i);
   for(int i=0;i<n;++i)if(popcount(g[i]&cubic)>=k)return false;
   return true;
 }
 void evaluate(){
   ++seen;
   if(!light())return;
   ++peeled;
   // Vertices not covered by the first deletion must still
   // contain a critical obstruction with at least n vertices.
   for(int i=0;i<n;i++)if(colour(g,full^bit(i)))return;
   ++passed;
   cosine::Test z;
   if(z.refuted(N,g,12))return;
   ++raw;
   if(z.refuted(N,g,40))return;
   ++left;
   cout<<N;
   for(int i=0;i<N;++i)cout<<" "<<g[i];
   cout<<endl;
 }
 void go(const Outer& a,int j,m fix){
   ++nodes;
   if(j==k){evaluate();return;}
   int p=a.before[j],lo=p<0?0:idx[p];
   for(int w=lo/64;w<4;++w)for(uint64_t u=avail[j][j].v[w];u;u&=u-1){
     int x=w*64+countr_zero(u);
     if(x<lo)continue;
     idx[j]=x;
     bool ok=true;
     m next=fix;
     each(i,fix){
       if(sym[i][x]<x){ok=false;break;}
       if(sym[i][x]>x)next^=bit(i);
     }
     if(!ok)continue;
     for(int l=j+1;l<k;l++){
       int z=(a.h[j]>>l&1)+2*bool(a.h[j]&a.h[l]);
       if(!avail[j+1][l].meet(avail[j][l],fit[z][x])){ok=false;break;}
     }
     if(!ok)continue;
     g[n+j]=(a.h[j]<<n)|masks[x];
     each(i,masks[x])g[i]|=bit(n+j);
     go(a,j+1,next);
     each(i,masks[x])g[i]^=bit(n+j);
   }
 }
 void run(){
   old=bit(n)-1;N=n+k;full=bit(N)-1;
   for(int i=0;i<n;++i)for(int j=0;j<n;++j)
      if(i!=j&&!(g[i]&g[j]))adj[i]|=bit(j);
   num=0;supports(0,0,old);
   if(N==21&&n==13){autos(0,0);assert(nSym==24);}
   // Compatibility of two neighbourhoods, with bits for adjacency
   // and for a common neighbour in the new graph respectively.
   for(int i=0;i<num;i++)for(int j=0;j<num;j++){
      int t=popcount(masks[i]&masks[j]);if(t>=2)continue;
      int b=bool(nb[i]&masks[j])||(N==21&&n==13&&popcount(masks[i])==2&&popcount(masks[j])==2);
      for(int s=0;s<4;s++)if(!((s&1)&&b)&&!((s&2)&&t))fit[s][i].add(j);
   }
   for(auto&a:L)if(a.k==k){
      for(int i=0;i<k;i++)avail[0][i]=req[min(3,a.deg[i])];
      go(a,0,bit(nSym)-1);
   }
 }
};
void status(){
 cerr<<"rows "<<rows<<" nodes "<<nodes<<" finals "<<seen<<" light "<<peeled<<" passed "<<passed<<" raw "<<raw<<" left "<<left<<" cpu "<<clock()/1e6<<endl;
}
}
namespace d4 {
using namespace common;
// Here every single deletion must fail but every double must succeed.
ll total=0,repair=0;
ll rows,tries,leaves,passed,left;
struct Solve{
 int n,r,d;
 m g[28]{},adj[24]{},full,old;
 struct Group{m v,nb;};
 vector<Group> choices[2][24];
 Group x[10];
 // A group consists of neighbours in R of one neighbour of the root.
 void groups(m s,m reach,m next){
   int k=popcount(s);
   for(int a=0;a<2;a++)if(k+a>=3&&k+a<d)
      each(i,s)choices[a][i].push_back({s,reach});
   if(k==d-1)return;
   each(i,next)groups(s|bit(i),reach|g[i],(_i&(_i-1))&adj[i]);
 }
 void join(m active){
   if(!active){
     ++leaves;
     for(int i=0;i<n;++i)if(colour(g,full^bit(i)))return;
     ++total;
     for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(!colour(g,full^bit(i)^bit(j)))return;
     ++repair;
     cosine::Test z;
     if(z.refuted(n,g,12))return;
     ++passed;
     if(z.refuted(n,g,40))return;
     ++left;
     cout<<n;for(int i=0;i<n;++i)cout<<" "<<g[i];
     cout<<endl;return;
   }
   int i=countr_zero(active);
   active^=bit(i);
   each(j,active)if(!(x[i].nb&x[j].v)){
      g[r+i]|=bit(r+j);g[r+j]|=bit(r+i);
      join(active^bit(j));
      g[r+i]^=bit(r+j);g[r+j]^=bit(r+i);
   }
 }
 // Choose disjoint groups, covering the compulsory degree-three vertices.
 void go(m next,m need,int i,m active){
   if(i==d){if(!need){
     ++tries;
     for(int q=0;q<d;q++){
        g[r+q]=x[q].v|bit(n-1);
        each(j,x[q].v)g[j]|=bit(r+q);
     }
     join(active);
     for(int q=0;q<r;q++)g[q]&=old;
   }return;}
   if(popcount(need)>(d-1)*(d-i))return;
   while(popcount(next)>=2*(d-i)){
     int j=countr_zero(need?need:next);
     for(int a=0;a<2;a++)for(auto b:choices[a][j])if(!(b.v&~next)){
       x[i]=b;go(next^b.v,need&~b.v,i+1,active|(a<<i));
     }
     if(need)return;
     next^=bit(j);
   }
 }
 void run(string f){
   r=(int)f[0]-63;assert(r<=22);
   d=n-r-1;assert(4<=d&&d<=8);
   int j=0;
   for(int s=1;s<r;s++)for(int t=0;t<s;t++,j++)
      if(((f[1+j/6]-63)>>(5-j%6))&1)g[s]|=bit(t),g[t]|=bit(s);
   m need=0,all=0;
   for(int i=0;i<r;++i){
      int a=popcount(g[i]);
      assert(a>=3&&a<=d);
      if(a==3)need|=bit(i);
      if(a<d)all|=bit(i);
   }
   if(popcount(all)<2*d||popcount(need)>d*(d-1))return;
   old=bit(r)-1;full=bit(n)-1;
   g[n-1]=(full^old)^bit(n-1);
   for(int i=0;i<r;++i)for(int j=0;j<r;++j)
      if(i!=j&&!(g[i]&g[j]))adj[i]|=bit(j);
   groups(0,0,all);
   go(all,need,0,0);
 }
};
void status(){
 cerr<<"rows "<<rows<<" tries "<<tries<<" leaves "<<leaves<<" d2 "<<total<<" pairs "<<repair<<" passed "<<passed<<" left "<<left<<" cpu "<<clock()/1e6<<endl;
}
}
int main(int argc,char**argv){
 std::string f;
 if(argc==1){
   while(std::cin>>f){
     d4::Solve s{};
     s.n=20;s.run(f);
     ++d4::rows;
   }
   d4::status();
 }else{
   int k=std::stoi(argv[1]);
   assert(1<=k&&k<=8);
   while(std::cin>>f&&f!="END")d2::L.emplace_back(f);
   int n;
   while(std::cin>>n){
     d2::Solve s{};
     assert((n>=13&&n+k<=20)||((n==13||n==15)&&n+k==21));
     s.n=n;s.k=k;
     for(int i=0;i<n;++i)std::cin>>s.g[i];
     s.run();
     ++d2::rows;
   }
   d2::status();
 }
}
