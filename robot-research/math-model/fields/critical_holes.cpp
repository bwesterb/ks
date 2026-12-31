// 049zzm. Minimum number and weight of deletions, and disjoint obstructions.
#include <bit>
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <cstdint>
#include <numeric>
using M=std::uint64_t;
constexpr M bit(int i){return M(1)<<i;}
struct Check{
    int n,T,w[48]{},p[48];
    M g[48]{},full;
    Check(const std::string& line){
       n=(int)line[0]-63;assert(0<n&&n<=46);
       M h[48]{};
       int q=0;
       for(int i=1;i<n;i++)for(int j=0;j<i;j++,q++)
           if(((int)line[1+q/6]-63)>>(5-q%6)&1){h[i]|=bit(j);h[j]|=bit(i);}
       std::iota(p,p+n,0);
       std::stable_sort(p,p+n,[&](int i,int j){return std::popcount(h[i])>std::popcount(h[j]);});
       T=0;full=bit(n)-1;
       for(int i=0;i<n;++i){
          for(int j=0;j<n;++j)if(h[p[i]]&bit(p[j])){
             g[i]|=bit(j);
             w[i]+=std::popcount(h[p[i]]&h[p[j]]);
          }
          assert(!(w[i]%2));
          w[i]/=2;
          T+=w[i];
       }
       assert(T%3==0);
       T/=3;
    }
    // Capital letters indicate the neighbours of corresponding
    // colour classes. Open a new colour only after the previous
    // class is in use, and prefer the most constrained vertex.
    bool colour(M left,M a,M b,M c,M d,M A,M B,M C,int room,int weight){
        if(!left)return true;
        M v=left&A&B&C;
        if(!v)v=left&((A&B)|(B&C)|(A&C));
        if(!v)v=left&(A|B|C);
        if(!v)v=left;
        int i=std::countr_zero(v);M x=bit(i),h=g[i];
        left^=x;
        if(!(A&x)&&colour(left,a|x,b,c,d,A|h,B,C,room,weight))return true;
        if(a&&!(B&x)&&colour(left,a,b|x,c,d,A,B|h,C,room,weight))return true;
        if(b&&!(C&x)&&colour(left,a,b,c|x,d,A,B,C|h,room,weight))return true;
        return room>0&&weight>=w[i]&&colour(left,a,b,c,d|x,A,B,C,room-1,weight-w[i]);
    }
    M label(M s){
       M b=0;
       for(int i=0;i<n;++i)if(s&bit(i))b|=bit(p[i]);
       return b;
    }
    bool find(int k,int cost){
        return colour(full,0,0,0,0,0,0,0,k,cost);
    }
};
// The nonempty sides of the pairs graph force opposite sides of a
// partition into two obstructions. For a partial partition, form a
// maximal properly colourable subset of the available free vertices
// together with a fixed side. A completion uses some excluded vertex.
struct Part : Check {
 using Check::Check;
 long long splits=0;
 M answer=0;
 bool ok(M x){
     return colour(x,0,0,0,0,0,0,0,0,0);
 }
 M clause(M a,M f,bool reverse){
    M fail=0;
    for(M s=f;s;){
      int t=reverse?63-std::countl_zero(s):std::countr_zero(s);
      M x=bit(t);s^=x;
      if(ok(a|x))a|=x;else fail|=x;
    }
    return fail;
 }
 bool solve(M a,M b){
    ++splits;
    if(ok(full^a)||ok(full^b))return false;
    if(!ok(a)){answer=a;return true;}
    if(!ok(b)){answer=b;return true;}
    M f=full^(a|b);
    M best=f,other=0;
    for(bool rev:{false,true}){
      for(int k=0;k<2;k++){
        M v=clause(k?b:a,f,rev);
        if(std::popcount(v)<std::popcount(best)){best=v;other=k;}
      }
      if(!(best&(best-1)))break;
    }
    assert(best);
    if(other)std::swap(a,b);
    for(M s=best;s;s&=s-1){
      M x=s&-s;
      if(solve(a|x,b))return true;
      b|=x;
    }
    return false;
 }
};
int main(){
 std::string s;int i=0;
 while(std::getline(std::cin,s)){
   Part g(s);++i;
   int k=0;
   while(k<=2&&!g.find(k,3*g.T))++k;
   for(int a=0;a<g.n;a++)assert(g.w[a]>0);
   assert(k>0&&k<=2);
   int u=0;
   while(u<=4&&!g.find(u,u))++u;
   assert(3<=u&&u<=4);
   std::cout<<i<<" "<<g.n<<" "<<g.T<<" "<<k<<" "<<u<<" "<<g.find(k,u);
   if(k==2){
     M h[48]{};
     int m=0;
     for(int a=0;a<g.n;a++)for(int b=0;b<a;b++)if(g.colour(g.full^bit(a)^bit(b),0,0,0,0,0,0,0,0,0)){
        h[a]|=bit(b);h[b]|=bit(a);++m;
     }
     M used=0,left=0,right=0;int t=0;bool bip=true;
     for(int a=0;a<g.n;a++)if(h[a]&&!(used&bit(a))){
        M u=bit(a),v=0; ++t;
        do{
          M old=u|v;
          for(int b=0;b<g.n;b++)if(u&bit(b))v|=h[b];
          for(int b=0;b<g.n;b++)if(v&bit(b))u|=h[b];
          if(old==(u|v))break;
        }while(true);
        if(u&v)bip=false;
        if(std::popcount(u|v)>std::popcount(left|right)){left=u;right=v;}
        used|=u|v;
     }
     std::cout<<" "<<m<<" "<<t<<" "<<bip<<" "<<g.n-std::popcount(used);
     if(bip){
       bool yes=g.solve(left,right);
       assert(!yes||(!g.ok(g.answer)&&!g.ok(g.full^g.answer)));
       std::cout<<" "<<yes<<" "<<g.splits<<" "<<g.label(g.answer);
     }
   }
   std::cout<<std::endl;
 }
}
