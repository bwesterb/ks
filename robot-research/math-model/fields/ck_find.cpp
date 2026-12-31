#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <array>
#include <string>
using namespace std;
using m=uint64_t;
constexpr m bit(int i){return m(1)<<i;}
#define each(i,M) for(m _##i=(M);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
m g[62],h[62];
int n;int c[62][62];
void read(string s){
 n=s[0]-63;assert(0<n&&n<=62);
 fill(g,g+n,0);
 int t=0;
 for(int i=0;i<n;++i)for(int j=0;j<i;++j){
    if(((s[1+t/6]-63)>>(5-t%6))&1)g[i]|=bit(j),g[j]|=bit(i);
    ++t;
 }
 for(int i=0;i<n;++i){
   h[i]=0;
   for(int j=0;j<n;++j)if(j!=i){
     m a=g[i]&g[j];assert(popcount(a)<=1);
     c[i][j]=a?countr_zero(a):-1;
     if(a&&!(g[i]&bit(j)))h[i]|=bit(j);
   }
 }
}
// Count Yu–Oh terminals touching distinct body diagonals, all
// terminals, rays subsequently generated, and rays touching Y.
using Record=array<int,4>;
Record yu;
void score(const int (&u)[4],m base){
    auto [a,b,q,d]=u;
    int p=c[c[a][b]][c[q][d]],r=c[c[a][q]][c[b][d]],k=c[c[a][d]][c[b][q]];
    if(min({p,r,k})<0||!(g[p]&bit(r))||!(g[p]&bit(k))||!(g[k]&bit(r)))return;
    m Y=base|bit(p)|bit(r)|bit(k);
    if(popcount(Y)!=13)return;
    m terminals=0;
    int body=0;
    for(int i:u){
       bool used=false;
       each(j,g[i]&Y)if(c[i][j]>=0){used=true;terminals|=bit(c[i][j]);}
       if(used)++body;
    }
    int supported=0;
    for(int i=0;i<n;++i)if(g[i]&Y)++supported;
    m mask=Y|terminals;
    for(;;){
       m previous=mask;
       for(int i=0;i<n;++i)if(popcount(g[i]&mask)>=2)mask|=bit(i);
       if(mask==previous)break;
    }
    yu=max(yu,Record{body,popcount(terminals),popcount(mask&~(Y|terminals)),supported});
}

// Enumerate quadruples U of body diagonals and their common
// normals, with the three required perpendicular pairs.
int search(){
 yu={-1,0,0,0};
 int best=0;
 for(int a=0;a<n;a++)each(b,h[a])if(b>a){
   m f=h[a]&h[b];
   each(q,f)if(q>b)each(d,f&h[q])if(d>q){
       int u[]={a,b,q,d};m x=bit(a)|bit(b)|bit(q)|bit(d);
       for(int i=0;i<4;i++)for(int j=0;j<i;j++)x|=bit(c[u[i]][u[j]]);
       if(popcount(x)<10)continue;
       if(!(g[c[a][b]]&bit(c[q][d]))||!(g[c[a][q]]&bit(c[b][d]))||!(g[c[a][d]]&bit(c[b][q])))continue;
       score(u,x);
       if(best==19)continue;
       do{
          auto [A,B,C,D]=u;
          int ca=c[D][c[D][A]],cb=c[C][c[C][B]],cc=c[A][c[A][C]],cd=c[B][c[B][D]],z=c[c[A][B]][c[C][D]];
          if(min({ca,cb,cc,cd,z})<0||ca==cb||cc==cd)continue;
          int v=c[ca][cb],w=c[cc][cd];
          if(min(v,w)<0||!(g[v]&bit(w))||!(g[z]&bit(v))||!(g[z]&bit(w)))continue;
          m y=x|bit(ca)|bit(cb)|bit(cc)|bit(cd)|bit(z)|bit(v)|bit(w);
          if(popcount(y)<17)continue;
          int t=c[c[A][C]][c[B][D]],e=c[c[A][D]][c[B][C]];
          if(t>=0)y|=bit(t);
          if(e>=0)y|=bit(e);
          best=max(best,popcount(y));
          if(best==19)break;
       }while(next_permutation(u,u+4));
   }
 }
 return best;
}
int main(){
 string s;
 while(cin>>s){
    read(s);
    cout<<n<<" "<<search();
    for(int a:yu)cout<<" "<<a;
    cout<<"\n";
 }
}
