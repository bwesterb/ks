#pragma once
// 056bp37. Generate the outside graphs with marked edges and vertices.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using m=unsigned;
using G=array<m,10>;
constexpr m bit(int i){return m(1)<<i;}
#define each(i,x)for(m _##i=(x);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
// At each choice split the remaining cells by adjacency. Equal keys
// give an isomorphism by matching the full rows in the displayed order.
struct Key{
 const G& g; int n; G best{};
 int p[10]{};
 void rec(int d,G cells,int k){
   if(d==n){
      G tmp{};
      for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(g[p[i]]&bit(p[j]))tmp[i]|=bit(j);
      if(tmp<best)best=tmp;
      return;
   }
   m todo=cells[0];
   while(todo){
      int a=countr_zero(todo);p[d]=a;
      each(j,todo)if(g[j]==g[a])todo^=bit(j);
      G next{};int h=0;
      for(int i=0;i<k;i++){
         m r=cells[i]&~bit(a),s=r&g[a];
         if(s)next[h++]=s;
         if(s!=r)next[h++]=r^s;
      }
      rec(d+1,next,h);
   }
 }
 G get(){
   best.fill(1024);
   G cells{};
   int d=0;
   for(int i=0;i<n;i++)cells[popcount(g[i])]|=bit(i);
   for(int i=0;i<n;i++)if(cells[i])cells[d++]=cells[i];
   rec(0,cells,d);return best;
 }
};
// The marked graph key includes the adjacency matrix of h and the
// anchor indicator for each row.
struct Key2{
 const G& g;const G& h;m A; int n; G best{};
 int p[10]{};
 void rec(int d,G cells,int k){
   if(d==n){
      G tmp{};
      for(int i=0;i<n;++i){
         int x=p[i];
         tmp[i]=(A>>x&1)<<(2*n);
         for(int j=0;j<n;++j){
             if(g[x]&bit(p[j]))tmp[i]|=bit(j);
             if(h[x]&bit(p[j]))tmp[i]|=bit(n+j);
         }
      }
      if(tmp<best)best=tmp;
      return;
   }
   m todo=cells[0];
   while(todo){
      int a=countr_zero(todo);p[d]=a;
      each(j,todo)if(g[j]==g[a]&&h[j]==h[a])todo^=bit(j);
      G next{};int r=0;
      for(int i=0;i<k;i++){
         m f=cells[i]&~bit(a),s=f&g[a],t=f&h[a];
         if(t)next[r++]=t;
         if(s!=t)next[r++]=s^t;
         if(s!=f)next[r++]=f^s;
      }
      rec(d+1,next,r);
   }
 }
 G get(){
   best.fill(bit(21));
   G cells{};
   multimap<int,int> order;
   for(int i=0;i<n;i++)order.emplace((A>>i&1)*50+4*popcount(g[i])+popcount(h[i]),i);
   int d=0,z=-1;
   for(auto [k,i]:order){if(z<k){z=k;d++;}cells[d-1]|=bit(i);}
   rec(0,cells,d);return best;
 }
};
template<class F>
void generate(int cap,F types){
 assert(1<=cap&&cap<=10);
 ios::sync_with_stdio(false);
 set<G> seen{G{}};
 for(int n=1;n<=cap;n++){
   set<G> out;
   int tried=0;
   // Add a new minimum-degree vertex, rejecting squares through it.
   for(const auto& g:seen){
      for(m subset=0;subset<bit(n-1);++subset){
         int a=popcount(subset);if(a>3)continue;
         G h=g;
         bool ok=true;
         for(int i=0;i<n-1&&ok;i++){
            if(subset&bit(i)){
               each(j,subset&(bit(i)-1))if(g[i]&g[j]){ok=false;break;}
               h[i]|=bit(n-1);
            }
            if(popcount(h[i])<a)ok=false;
         }
         if(!ok)continue;
         h[n-1]=subset;++tried;
         out.insert(Key{h,n}.get());
      }
   }
   swap(out,seen);

   int count=0;
   for(auto& h:seen)if(h[0])++count;
   auto total=types(n,seen);
   cerr<<n<<' '<<tried<<' '<<seen.size()<<' '<<count<<' '<<total<<'\n';
 }
 cout<<"0\n";
}
