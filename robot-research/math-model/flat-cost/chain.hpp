// 032f and 105c. One translation unit, one solver per process.
// Integer test of positive variables A,B along a path-generated graph.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <bit>
#include <numeric>
#include <vector>
#include <cstdint>
namespace Chain {
using namespace std;
using Mask=unsigned;
using Graph=array<Mask,32>;
int first(Mask x){return countr_zero(x);}
Mask bit(int i){return 1u<<i;}
#define BITS(b, m) for (uint32_t b##_ = (m), b; b##_ && ((b = __builtin_ctz(b##_)), true); b##_ &= b##_ - 1)
#include "line.hpp"
struct Row {
    unsigned n, mask, sel;
    Graph G;
    int path(int i) const {return (sel>>(5*i))&31;}
};
bool signs(const Graph&G,int n,unsigned m){
    Graph g{};
    BITS(i,m)g[i]=G[i]&m;
    return Linear().reduce(g,n);
}
// If reach is requested, report the largest closure of any path.
// Otherwise the search can stop at a positive case reaching every vertex.
// The input graph must have zero entries outside vertices in each used row.
int seed(Row& out,int *reach=nullptr, Mask vertices=0){
        int n=out.n;
        const auto& G=out.G;
        if(!vertices)vertices=bit(n)-1;
        int rx=0,ex=-1,r0=0,selected[4]{};
        uint32_t mask=0;
        // Interchanging the endpoints of a matched pair within N(i)
        // or N(j) leaves the closure unchanged.
        BITS(i,vertices) BITS(j,G[i]&((1u<<i)-1)){
           uint32_t a=G[i]&~(G[j]|(1u<<j)),b=G[j]&~(G[i]|(1u<<i));
           BITS(p,a) if(G[p]&a&((1u<<p)-1))a^=1u<<p;
           BITS(q,b) if(G[q]&b&((1u<<q)-1))b^=1u<<q;
           BITS(p,a) BITS(q,b){
               uint32_t keep=(1u<<p)|(1u<<q)|(1u<<i)|(1u<<j);
               // 'seen' is the union of neighbourhoods processed so far.
               // Seeing a vertex a second time puts it in the closure.
               uint32_t seen=0,todo=keep;
               while(todo){
                   int u=__builtin_ctz(todo);
                   todo&=todo-1;
                   todo|=G[u]&seen&~keep;
                   seen|=G[u];keep|=todo;
               }
               int cnt=__builtin_popcount(keep);
               if(cnt>r0)r0=cnt;
               if(cnt<10)continue;
               int e=0;
               BITS(u,keep)e+=__builtin_popcount(G[u]&keep);
               e=e/2-2*cnt+5;
               if(e>ex || (e==ex&&cnt>rx)){
                   ex=e;rx=cnt;mask=keep;
                   selected[0]=p;selected[1]=i;selected[2]=j;selected[3]=q;
                   if(!reach && e>0 && keep==vertices)goto done;
               }
           }
        }
done:
        out.mask=mask;
        out.sel=selected[0]|(selected[1]<<5)|(selected[2]<<10)|(selected[3]<<15);
        if(reach)*reach=r0;
        return ex;
}
namespace Formula {
using I=long long;
constexpr int stride=128;
// The key of A^i B^j is stride*i+j. The mass of a direction
// is the sum of absolute coefficients over its three components.
struct Term{int key;I w;};
using Poly=vector<Term>;
struct Dir {
   Poly c[3]; I mass;int top;
};
struct Acc {
   array<I,stride*stride> box{};
   array<int,stride*stride> queue{};
   array<bool,stride*stride> used{};
   int len=0;
   void add(const Poly& x,const Poly& y,int shift,I sign){
       for(auto a:x)for(auto b:y){
           int k=a.key+b.key+shift;
           if(!used[k]){used[k]=true;queue[len++]=k;}
           box[k]+=sign*a.w*b.w;
       }
   }
   void collect(Poly &p){
      p.clear();
      for(int i=0;i<len;i++){
         int k=queue[i]; if(box[k])p.push_back({k,box[k]});
         box[k]=0;used[k]=false;
      }
      len=0;
   }
};
Acc acc;
// Divide by common powers of A,B and the integer content.
bool prepare(Dir &v){
   int mi=128,mj=128;
   I factor=0;
   for(auto &p:v.c)for(auto z:p){
      mi=min(mi,z.key/stride);mj=min(mj,z.key%stride);
      factor=gcd(factor,abs(z.w));
   }
   if(!factor)return false;
   int shift=mi*stride+mj;
   v.mass=0;v.top=0;
   for(auto &p:v.c)for(auto &z:p){
       z.key-=shift;z.w/=factor;
       v.mass+=abs(z.w);
       v.top=max(v.top,max(z.key/stride,z.key%stride));
   }
   return true;
}
// Each ordered component pair occurs at most once in a dot or
// cross product. The output mass is bounded by the product of
// the input masses. The diagonal metric adds at most one to
// each partial degree. When a bound fails we give up on the path.
bool allow(const Dir& u,const Dir& v){return u.top+v.top+1<stride&&u.mass<=(I(1)<<60)/v.mass;}
int weights[3]={stride,1,0};
bool cross(const Dir& u,const Dir& v,Dir &z){
   for(int k=0;k<3;++k){
       int i=(k+1)%3,j=(k+2)%3;
       int add=weights[i]+weights[j];
       acc.add(u.c[i],v.c[j],add,1);acc.add(u.c[j],v.c[i],add,-1);
       acc.collect(z.c[k]);
   }
   return prepare(z);
}
void dot(const Dir& u,const Dir& v,Poly& f){
   for(int i=0;i<3;i++)acc.add(u.c[i],v.c[i],weights[i],1);
   acc.collect(f);
}
bool constant_sign(const Poly& f){
   int s=0;for(auto a:f)s|=a.w<0?1:2;
   return s==1||s==2;
}
Dir d[32];
#ifdef CHAIN_SURVEY
vector<Poly> polys;
#endif
Mask proof,parents[32],anc[32];int tail=-1,last=-1;
// 1 or 2 is a contradiction. 4 means the size limit intervened.
// 3 means all surplus equations vanished as polynomials.
// 0 means at least one equation was nonzero and the test was inconclusive.
int check(const Row &a){
    bool nonzero=false;
#ifdef CHAIN_SURVEY
    polys.clear();
#endif
    proof=0;last=tail=-1;
    int initial[4][3]={{0,1,1},{1,0,0},{0,1,0},{1,0,1}};
    Mask keep=0;
    for(int i=0;i<4;i++){
       int v=a.path(i);keep|=bit(v);
       for(int j=0;j<3;j++){
          d[v].c[j].clear();
          if(initial[i][j])d[v].c[j].push_back({0,1});
       }
       prepare(d[v]);anc[v]=bit(v);parents[v]=0;
    }
    // Retain the first six vertices even when an equation depends on
    // fewer ancestors, to justify the positive-coordinate chart.
    proof=keep;
    int count=4;
    while(keep!=a.mask){
       Mask todo=keep^a.mask;
       // Prefer low partial degrees, then small coefficient masses.
       int cand=-1,one=-1,two=-1;
       long long best=LLONG_MAX;
       BITS(v,todo){
           Mask nb=a.G[v]&keep;
           if(popcount(nb)<2)continue;
           BITS(i,nb)BITS(j,nb&(bit(i)-1)){
              long long score=(d[i].top+d[j].top)*100000+bit_width((unsigned long long)d[i].mass)+bit_width((unsigned long long)d[j].mass);
              if(score<best){best=score;one=i;two=j;cand=v;}
           }
       }
       assert(cand>=0);
       if(!allow(d[one],d[two]))return 4;
       anc[cand]=anc[one]|anc[two]|bit(cand);
       parents[cand]=bit(one)|bit(two);
       if(++count<=6)proof|=bit(cand);
       if(!cross(d[one],d[two],d[cand])){proof|=anc[cand];return 1;}
       BITS(u,a.G[cand]&keep&~bit(one)&~bit(two)){
           if(!allow(d[u],d[cand]))return 4;
           Poly f;
           dot(d[u],d[cand],f);
           if(!f.empty())nonzero=true;
           if(constant_sign(f)){
              proof|=anc[cand]|anc[u];tail=u;last=cand;
              return 2;
           }
#ifdef CHAIN_SURVEY
           if(!f.empty())polys.push_back(move(f));
#endif
       }
       keep|=bit(cand);
    }
    return nonzero ? 0 : 3;
}
}
#ifdef CHAIN_SURVEY
#include "chain_finite.hpp"
#endif
} // namespace Chain
#undef BITS
