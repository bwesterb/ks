// Golden planes, independent transversals, see 106c.
// Input consists of the thirteen poles from domination.py, then graph6.
// The linear forms are reduced only after choosing integral coefficients.
// A survivor of this necessary test must be checked exactly by pairs.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using m=uint32_t;
using I=long long;
constexpr m bit(int i){return m(1)<<i;}
#define each(i,M) for(m _##i=(M);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
constexpr int maxn=14;
constexpr I p=1000039,phi=228804;
struct V{
 I x,y,z;
 bool zero()const{return !x&&!y&&!z;}
};
V D(V a){return {phi*a.x%p,(phi+1)*a.y%p,a.z};}
V cross(V a,V b){return {(a.y*b.z-a.z*b.y)%p,(a.z*b.x-a.x*b.z)%p,(a.x*b.y-a.y*b.x)%p};}
I dot(V a,V b){return (a.x*b.x+a.y*b.y+a.z*b.z)%p;}
// The representative of each endpoint is s*a + t*b.
struct L{V a,b;};
V P[13],A[13];
L rot(L x,int j){return {cross(D(x.a),A[j]),cross(D(x.b),A[j])};}
V quad(L v,L w){
 auto a=D(v.a),b=D(v.b);
 return {dot(a,w.a),(dot(a,w.b)+dot(b,w.a))%p,dot(b,w.b)};
}
int n,y[maxn],mate[maxn];
m g[maxn],U;
L v[maxn];
I ng[12],nm[12],nt[12],sol[12],zero[12],one[12];
string word;
bool indep(m available,int wanted){
 if(!wanted)return true;
 while(popcount(available)>=wanted){
   int v=countr_zero(available);available^=bit(v);
   if(indep(available&~g[v],wanted-1))return true;
 }
 return false;
}
// Each edge gives a coefficient row on (s^2, s*t, t^2).
// The cross product of two independent rows must lie on ac=b^2.
// No division or assumption on a specialised parameter is used.
void test(){
#ifdef GOLDEN_VIRTUAL
 int h=n;
#else
 int h=n/2;
#endif
 ++nt[h];
 V ref{},pt{};
 for(int i=0;i<n;++i)each(j,g[i]&(bit(i)-1)){
   V q=quad(v[i],v[j]);
   if(q.zero())continue;
   if(!pt.zero()){
     if(dot(pt,q))return;
   }else if(!ref.zero()){
     pt=cross(q,ref);
     if((pt.y*pt.y-pt.x*pt.z)%p)return;
   }else ref=q;
 }
 ++sol[h];
 if(ref.zero())++zero[h];else if(pt.zero())++one[h];
 cout<<word<<" ";
 for(int i=0;i<n;++i)cout<<char('a'+y[i]);
 cout<<" ";for(int i=0;i<n;++i)cout<<char('a'+mate[i]);cout<<"\n";
}
// Bit j in masks[a] says the j-th pole colouring omits pole a.
m masks[13];
void place(m seen,m colours){
 if(seen==U){test();return;}
 int best=-1,w=-1;
 each(i,U^seen){
    int h=popcount(g[i]&seen)*100+popcount(g[mate[i]]&seen)*10+popcount(g[i]);
    if(h>w){best=i;w=h;}
 }
 int i=best,j=mate[i];
 assert(!seen||(g[i]&seen));
 for(int a=0;a<13;a++){
   if(!(colours&masks[a]))continue;
   bool ok=true;
   each(q,seen){
      if(((g[i]|g[j])&bit(q))&&(a==y[q]||!dot(P[a],A[y[q]]))){ok=false;break;}
      if((g[q]&(g[i]|g[j]))&&a==y[q]){ok=false;break;}
   }
   if(!ok)continue;
   // After the first pair every new endpoint is determined by
   // the assigned pole and one already placed neighbour.
   if(!seen){
      V r=cross(A[a],A[a==2?7:2]),t=cross(A[a],D(r));
      v[i]={r,t};
   }else v[i]=rot(v[countr_zero(g[i]&seen)],a);
   if(i!=j)v[j]=rot(v[i],a);
   y[i]=y[j]=a;
   place(seen|bit(i)|bit(j),colours&masks[a]);
 }
}
// Minimality under deletion of a pair is tested before its placement.
void match(m left){
 if(!left){++nm[n/2];place(0,bit(30)-1);return;}
 int i=countr_zero(left);
 each(j,left&g[i]){
    if(g[i]&g[j])continue;
    if(!indep(U^bit(i)^bit(j),n/2-1))continue;
    mate[i]=j;mate[j]=i;match(left^bit(i)^bit(j));
 }
}
#ifdef GOLDEN_VIRTUAL
// In this variant there is one additional required edge z,w.
// Its endpoints can each be unmatched in the ordinary matching.
int z,w;
m req[12];

bool satisfiable(int t,m available){
 if(!t)return true;
 each(i,req[t-1]&available)
    if(satisfiable(t-1,available&~g[i]))return true;
 return false;
}

void finish_matching(m left,int t){
 if(!left){
   req[t++]=bit(z)|bit(w);
   if(satisfiable(t,U))return;
   for(int a=0;a<t;++a){
      swap(req[a],req[t-1]);
      bool ok=satisfiable(t-1,U);
      swap(req[a],req[t-1]);
      if(!ok)return;
   }
   ++nm[n];place(0,bit(30)-1);
   return;
 }
 int i=countr_zero(left);
 each(j,left&g[i]){
    mate[i]=j;mate[j]=i;
    req[t]=bit(i)|bit(j);
    finish_matching(left^bit(i)^bit(j),t+1);
 }
}

void virtual_edge(int next,m left,int t){
 if(next==2){finish_matching(left,t);return;}
 int i=next?w:z;
 mate[i]=i;
 virtual_edge(next+1,left,t);
 each(j,left&g[i]){
    mate[i]=j;mate[j]=i;
    req[t]=bit(i)|bit(j);
    virtual_edge(next+1,left^bit(j),t+1);
 }
}
#endif

int main(){
 assert((phi*phi-phi-1)%p==0);
 for(int i=0;i<13;++i){
  I x[6];for(auto& t:x){I a,b;cin>>a>>b;t=(a+b*phi)%p;}
  P[i]={x[0],x[1],x[2]};A[i]=D(P[i]);
 }
 int count=0;
 for(m s=0;s<bit(13);++s){
  bool ok=true;
  for(string t:{"chl","dim","ghk","gij"}){
   int c=0;for(char a:t)c+=bool(s&bit(a-'a'));
   if(c!=1)ok=false;
  }
  each(i,s)each(j,s&(bit(i)-1))if(!dot(P[i],A[j]))ok=false;
  if(ok){each(i,(bit(13)-1)^s)masks[i]|=bit(count);++count;}
 }
 assert(count==30);
 int ne=0;
 for(int i=0;i<13;++i)for(int j=0;j<i;++j)ne+=dot(A[i],P[j])==0;
 assert(ne==23);
 while(cin>>word){
   n=word[0]-63;
#ifdef GOLDEN_VIRTUAL
   if(n>11)continue;
#else
   if(n%2)continue;
#endif
   assert(word.size()==size_t(1+(n*(n-1)/2+5)/6));
   assert(n<=maxn);
   U=bit(n)-1;
   int t=0;
   for(int i=0;i<n;++i){
    g[i]=0;
    for(int j=0;j<i;++j,++t)if(((word[1+t/6]-63)>>(5-t%6))&1){
     g[i]|=bit(j);g[j]|=bit(i);
    }
   }
#ifndef GOLDEN_VIRTUAL
   if(indep(U,n/2))continue;
#endif
   bool ok=true;
   each(i,U){
    if(popcount(g[i])<2)ok=false;
    each(j,g[i])if(g[i]&g[j])ok=false;
   }
   m r=1;
   for(int i=0;i<n;i++)each(j,r)r|=g[j];
   if(!ok||r!=U)continue;
#ifdef GOLDEN_VIRTUAL
   ++ng[n];
   for(z=0;z<n;++z)each(j,g[z]& (bit(z)-1)){
       w=j;
       virtual_edge(0,U^bit(z)^bit(w),0);
   }
#else
   ++ng[n/2];match(U);
#endif
 }
 for(int t=1;t<=11;t++){
   if(t>7&&!ng[t])continue;
   cerr<<t<<" "<<ng[t]<<" "<<nm[t]<<" "<<nt[t]<<" "<<sol[t]<<" "<<zero[t]<<" "<<one[t]<<endl;
 }
}
