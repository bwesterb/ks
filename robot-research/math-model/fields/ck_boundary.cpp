// Count supported outsiders in completions of the CK19 graph.
// The input is one graph6 word per outside graph. See 049n.
#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using m=uint32_t;
using d=uint64_t;
const int k=19;
const int G=12;
constexpr d unit(d i){return d(1)<<i;}
constexpr m bit(int i){return m(1)<<i;}
#define each(i,M) for(auto _##i=(M);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
struct V {
  int x=0,y=0,z=0;
  bool operator==(const V&)const=default;
  bool operator<(const V&w)const{return array<int,3>{x,y,z}<array<int,3>{w.x,w.y,w.z};}
  explicit operator bool()const{return x||y||z;}
};
using ll=long long;
constexpr ll dot(V a,V b){return ll(a.x)*b.x+ll(a.y)*b.y+ll(a.z)*b.z;}
V cross(V a,V b){
 ll x=ll(a.y)*b.z-ll(a.z)*b.y,y=ll(a.z)*b.x-ll(a.x)*b.z,z=ll(a.x)*b.y-ll(a.y)*b.x;
 ll t=gcd(gcd(x,y),z);
 if(!t)return {};
 if((x?x:y?y:z)<0)t=-t;
 x/=t;y/=t;z/=t;
 if(max({abs(x),abs(y),abs(z)})>10000000)return {};
 return {(int)x,(int)y,(int)z};
}
const V core[k]={ {0,0,1},{0,1,-1},{0,1,0},{0,1,1},{1,-1,-1},{1,-1,0},{1,-1,1},{1,0,-1},{1,0,0},{1,0,1},{1,1,-1},{1,1,0},{1,1,1},{1,2,-1},{1,2,0},{1,2,1},{2,-1,-1},{2,-1,0},{2,-1,1} };
m edges[k],sup[64],fro[64],K[12];
d s1=(unit(20)-2),s2=~(unit(20)-1),oldedge,inc[19],compat[4][64],needed[12],bad[12];
V pos[64]; int photos;
using dom=array<d,G>;
using geo=array<V,G>;
using graph=array<m,G>;
graph g;
int n;
m paired[G];
int triples[20],tn;
d domain[G];
m U;
m neighbours(V x){m r=0;for(int a=0;a<k;a++)if(!dot(core[a],x))r|=bit(a);return r;}
int signature(V x){
 if(!x)return -1;
 for(int a=0;a<k;a++)if(x==core[a])return -1;
 m p=neighbours(x);
 if(!p)return 0;
 if(has_single_bit(p))return countr_zero(p)+1;
 for(int i=20;i<64;i++)if(pos[i]==x)return i;
 return -1;
}
// Domain bit 0 means no support in P, bits 1..19 single supports.
// The other 44 positions are determined by two neighbours in P.
void init(){
 for(int i=0;i<k;i++){sup[i+1]=bit(i);edges[i]=neighbours(core[i]);}
 int t=20;
 for(int i=0;i<k;i++)for(int j=0;j<i;j++){
  V x=cross(core[i],core[j]);
  if(find(core,core+k,x)!=core+k)continue;
  assert(neighbours(x)==(bit(i)|bit(j)));
  sup[t]=bit(i)|bit(j);
  pos[t]=x;
  if(!dot(core[i],core[j]))oldedge|=unit(t);
  t++;
 }
 assert(t==64&&popcount(oldedge)==12);
 vector<m> T;
 for(int i=0;i<k;i++)each(j,edges[i])if(j>i)each(h,edges[i]&edges[j])if(h>j)T.push_back(bit(i)|bit(j)|bit(h));
 for(m c=0;c<bit(k);c++){
  bool ok=true;
  each(i,c)if(c&edges[i]){ok=false;break;}
  if(!ok)continue;
  for(m r:T)if(!(c&r)){ok=false;break;}
  if(ok)K[photos++]=c;
 }
 assert(photos==12);
 for(int i=0;i<64;i++){
  each(j,sup[i]){inc[j]|=unit(i);fro[i]|=edges[j];}
  for(int s=0;s<12;s++) {
   if(sup[i]&K[s])bad[s]|=unit(i);
   else if(oldedge&unit(i))needed[s]|=unit(i);
  }
  for(int j=0;j<64;j++)for(int f=0;f<4;f++){
   if((f&2)&&(sup[i]&sup[j]))continue;
   if((f&1)&&(fro[i]&sup[j]))continue;
   if(i>=20&&j>=20&& (i==j||((!dot(pos[i],pos[j]))!=bool(f&1))))continue;
   if((f&1)&&((i>=20&&j>=1&&j<20)||(j>=20&&i>=1&&i<20))){
    int big=max(i,j),small=min(i,j);
    if(signature(cross(pos[big],core[small-1]))!=small)continue;
   }
   compat[f][i]|=unit(j);
  }
 }
}
m notri;
m kind[G][G];
void prepare(string line){
 n=line[0]-63;assert(n<=G);
 U=bit(n)-1;g={};
 int u=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  if(((line[1+u/6]-63)>>(5-u%6))&1)g[i]|=bit(j),g[j]|=bit(i);
  u++;
 }
 tn=0;notri=U;
 for(int i=0;i<n;i++){
  paired[i]=g[i];
  for(int j=0;j<n;j++){
   kind[i][j]=(g[i]>>j&1)+2*bool(g[i]&g[j]);
   if(kind[i][j]==3)paired[i]^=bit(j);
   if(i<j&&kind[i][j]==3){
    int a=countr_zero(g[i]&g[j]);
    if(j<a)triples[tn++]=bit(i)|bit(j)|bit(a),notri&=~(bit(i)|bit(j)|bit(a));
   }
  }
  assert(g[i]);
  domain[i]=popcount(g[i])==1?s2:popcount(g[i])==2||notri&bit(i)?s1|s2:~d(0);
  if(!paired[i]&&(notri&bit(i)))domain[i]=oldedge;
 }
}
// Keep domains of supports and any fully determined rays.
// A cross product exceeding the safe storage limit is left unknown.
struct State{
 dom D;
 geo P;
 m assigned=0,placed=0;
 bool force(int i,V a){
  if(!a)return true;
  if(placed&bit(i))return P[i]==a;
  each(j,placed)if(a==P[j]||(!dot(a,P[j])!=bool(g[i]&bit(j))))return false;
  int p=signature(a);
  if(p<0||!(D[i]&unit(p)))return false;
  D[i]=unit(p);P[i]=a;placed|=bit(i);
  return true;
 }
 bool prop(){
  while(true){
   bool change=false;
   each(i,U^assigned)if(has_single_bit(D[i])){
    int p=countr_zero(D[i]);assigned|=bit(i);change=true;
    if(p>=20&&!force(i,pos[p]))return false;
    each(j,U^assigned)if(!(D[j]&=compat[kind[i][j]][p]))return false;
   }

   each(i,U^assigned){
      d may[4]={};
      bool have[4]={};
      each(j,U^assigned)if(j!=i){
        int t=kind[i][j];
        if(!(t&1)&&popcount(D[i])>=4)continue;
        if(!have[t]){
          each(a,D[i])may[t]|=compat[t][a];
          have[t]=true;
        }
        if(D[j]&~may[t]){
           change=true;if(!(D[j]&=may[t]))return false;
        }
      }
   }
   each(i,U^placed){
    m r=g[i]&placed;
    if(!r)continue;
    int a=countr_zero(r);r^=bit(a);
    V v;
    if(r)v=cross(P[a],P[countr_zero(r)]);
    else if(assigned&bit(i)){
     int j=countr_zero(D[i]);
     assert(j<=k);if(j)v=cross(P[a],core[j-1]);
    }
    if(v){if(!force(i,v))return false;change=true;}
   }

   each(i,notri){
    m r=0,ws=0;
    each(j,paired[i]){
     m f=0;each(t,D[j])f|=sup[t];
     r|=f;
    }
    d may=oldedge;
    each(h,r)may|=inc[h];
    if(D[i]&~may){
      if(!(D[i]&=may))return false;
      change=true;
    }
    if(has_single_bit(D[i])&&!(D[i]&oldedge)){
      d needs=0;each(h,sup[countr_zero(D[i])])needs|=inc[h];
      each(j,paired[i])if(D[j]&needs)ws|=bit(j);
      if(!ws)return false;
      if(has_single_bit(ws)){
       d& e=D[countr_zero(ws)];
       if(e&~needs)e&=needs,change=true;
      }
    }
   }
   if(!change)return true;
  }
 }

};
using I = long long;
m Boundary, Zeros[4096];int NZ;
m mayeq[12][12];
I nodes,leaves;

d root_mask=0;
void sym(){
 for(int i=1;i<64;i++){
  V x=i<20?core[i-1]:pos[i];int best=i;
  for(int j=0;j<3;j++){
   x=V{-x.y,x.x,x.z};
   if((x.x?x.x:x.y?x.y:x.z)<0)x=V{-x.x,-x.y,-x.z};
   int t=i<20?find(core,core+k,x)-core+1:find(pos+20,pos+64,x)-pos;
   assert(i<20?t<20:t<64);
   best=min(best,t);
  }
  if(best==i)root_mask|=unit(i);
 }
}
int MAXN=6;
// A row is an old colouring s and an outside colouring projected
// to the supported positions ys. Try all ways to prevent its extension.
bool choice(int s,m ys,State& h,int& best, int& bm, int& bc){
 int w=0;
 m zs=Boundary^ys;
 each(i,Boundary){
  d bad1=(ys&bit(i)?bad[s]:needed[s]);
  if(!(h.D[i]&~bad1))return true;
  w+=bool(h.D[i]&bad1);
  if(w>=best)return true;
 }
 each(i,zs){
  each(j,zs&paired[i]&(bit(i)-1)){
   m sh=mayeq[i][j]&~K[s];
   if(!sh)continue;
   each(t,sh)if(!((h.D[i]|h.D[j])&~inc[t]))return true;
   w+=popcount(sh);if(w>=best)return true;
  }
 }
 if(!w)return false;
 best=w;bc=s;bm=ys;return true;
}
bool sat(State h,int depth=0){
 ++nodes;
 if(!h.prop())return false;
 m pp[12]{};
 each(i,Boundary){
  if(h.D[i]&s1)pp[i]|=m(h.D[i]>>1)&(bit(k)-1);
  each(t,h.D[i]&s2)pp[i]|=sup[t];
 }
 each(i,Boundary)each(j,paired[i]&Boundary)mayeq[i][j]=pp[i]&pp[j];
 int best=1000000,bs,bm;
 for(int s=0;s<12;s++)for(int l=0;l<NZ;l++)if(!choice(s,Zeros[l],h,best,bm,bs))return false;
 if(best==1000000){
   int v=-1;
   each(i,Boundary&~h.assigned)if(v<0||popcount(h.D[i])<popcount(h.D[v]))v=i;
   if(v<0){++leaves;return true;}
   each(t,h.D[v]){
    h.D[v]=unit(t);
    if(sat(h,depth+1))return true;
   }
   return false;
 }
 each(i,Boundary){
  d bad1=(bm&bit(i)?bad[bs]:needed[bs]);
  if(h.D[i]&bad1){
   State h1=h;h1.D[i]&=bad1;
   if(sat(h1,depth+1))return true;
   if(!(h.D[i]&=~bad1))return false;
  }
 }
 m zs=Boundary^bm;
 each(i,zs)each(j,zs&paired[i]&(bit(i)-1)){
  each(t,(pp[i]&pp[j]&~K[bs])){
    State h1=h;
    if(!(h1.D[i]&=inc[t])||!(h1.D[j]&=inc[t]))continue;
    if(sat(h1,depth+1))return true;
  }
 }
 return false;
}

int lab[1<<G],nn;
vector<m> solutions[13];

// Record all independent sets meeting all outside triples. If a
// common vertex of all missed triples exists, record the independent
// set also for deletion of exactly that vertex.
void enum_ind(m available,m selected,m omitted=0){
 if(!available){

  for(int j=0;j<tn;++j){
   m t=triples[j];
   if(t&selected)continue;
   if(!omitted)omitted=t;else omitted&=t;
   if(!omitted)return;
  }
  if(!omitted)solutions[12].push_back(selected);
  else each(i,omitted)solutions[i].push_back(selected);
  return;
 }
 int i=countr_zero(available);available^=bit(i);
 enum_ind(available,selected);
 enum_ind(available&~g[i],selected|bit(i));
}

// A deletion of an unsupported outsider must enlarge the relation
// on the boundary. All other constraints see only these positions.
bool critical(m B){
 ++nn;NZ=0;
 for(auto x:solutions[12])if(lab[x&B]!=nn){
    lab[x&B]=nn; Zeros[NZ++]=x&B;
 }
 each(i,U^B){
  bool diff=false;
  for(auto x:solutions[i])if(lab[x&B]!=nn){diff=true;break;}
  if(!diff)return false;
 }
 sort(Zeros,Zeros+NZ,[](m a,m b){return popcount(a)<popcount(b);});
 return true;
}
#ifndef CK_BOUNDARY_LIBRARY
I countK[13],countC[13],countF[13],countO[13];
int main(){
 init();sym();
 string line;
 int progress=0;
 while(cin>>line){
  if(++progress%2000==0)cerr<<"graphs "<<progress<<" nodes "<<countF[MAXN]<<" survivors "<<countO[MAXN]<<endl;
  prepare(line);m active=U^notri;
  for(int i=0;i<n;++i)if(popcount(g[i])<3)active&=~bit(i);
  if(!active||n-popcount(active)>MAXN)continue;
  for(auto&v:solutions)v.clear();
  enum_ind(U,0);
  for(m t=active;t;t=(t-1)&active){
    m B=U^t;int k0=popcount(B);
    if(k0>MAXN)continue;
    ++countK[k0];if(!critical(B))continue;
    ++countC[k0];Boundary=B;
    State h{};
    for(int i=0;i<n;++i)h.D[i]=(B&bit(i)?domain[i]&~d(1):d(1));

    int best=-1,bw=-1000;
    each(i,B){
      int w=10*popcount(g[i]&B)+popcount(g[i])-popcount(h.D[i]);
      if(w>bw){best=i;bw=w;}
    }
    if(best>=0)h.D[best]&=root_mask;
    nodes=0;
    if(sat(h)){
      ++countO[k0];
      cout<<line<<" "<<B<<" "<<k0<<" "<<nodes<<endl;
    }
    countF[k0]+=nodes;
  }
 }
 cerr<<"graphs "<<progress<<endl;
 for(int i=0;i<=12;++i)if(countK[i])cerr<<i<<" "<<countK[i]<<" "<<countC[i]<<" "<<countF[i]<<" "<<countO[i]<<"\n";
}
#endif
