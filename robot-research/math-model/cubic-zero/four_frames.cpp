// 091q. Cover four arbitrary real frames at every angle between two stars.
// Tick enclosures and the initial elementary functions follow star_margin.cpp.
// Directed integer bounds only. Assertions must stay enabled.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <string>
#include <cassert>
#include <cstdint>
#include <iostream>

using namespace std;
using Long=int64_t;
using Wide=__int128_t;
constexpr int N=2048,Q=1<<20;
constexpr Long Q2=Long(Q)*Q;
struct Range {int lo,hi;};
Range operator+(Range x,Range y){return{x.lo+y.lo,x.hi+y.hi};}
Range operator-(Range x,Range y){return{x.lo-y.hi,x.hi-y.lo};}
Range operator-(Range x){return{-x.hi,-x.lo};}

Range cosines[N+1];
int height_low[N+1],height_high[N+1],ratioQ[Q+1];
constexpr Long sq(int t){return Long(t)*t;}
void initialise(){
    for(int i=0;i<=N;i++){
        auto& [l,h]=cosines[i];
        if(!(cin>>l>>h))throw 1;
        assert(0<=l&&l<=h&&h<=Q);
        height_low[i]=Long(N+2*i)*Q/(3*N);
        height_high[i]=(Long(N+2*i)*Q+3*N-1)/(3*N);
    }
    for(int h=0;h<Q;h++){
        Long a=Long(h)*Q2/(Q-h);
        int l=0,r=1<<30;
        while(r-l>1){
            int m=l+(r-l)/2;
            if(sq(m)<=a)l=m;
            else r=m;
        }
        assert(sq(l)<=a&&sq(r)>a);
        ratioQ[h]=l;
    }
    ratioQ[Q]=1<<30;
}

// N ticks per quarter turn, 4N per circle.
Range at(int j){
    j=abs(j)%(4*N);
    if(j>2*N)j=4*N-j;
    return j<=N?cosines[j]:-cosines[2*N-j];
}
Range cosine(Range t){
    assert(t.lo<=t.hi);
    auto a=at(t.lo),b=at(t.hi);
    int l=min(a.lo,b.lo),h=max(a.hi,b.hi);
    int d=t.hi-t.lo,u=(t.lo%(4*N)+4*N)%(4*N);
    if(u==0||u+d>=4*N)h=Q;
    if((u<=2*N&&u+d>=2*N)||u+d>=6*N)l=-Q;
    return {l,h};
}

// Bound atan(sqrt(h) tan(beta)), in ticks. The height is indexed
// by k, with h = (N+2k)/(3N). Compare nonnegative squared products.
struct Entry{uint16_t l,h; bool valid;};
Entry cache[N+1][N+1];
Range tilt(int k,int beta){
    assert(0<=k&&k<=N&&0<=beta&&beta<=N);
    Entry& old=cache[k][beta];
    if(old.valid)return{old.l,old.h};
    int a=0,b=N;
    while(b-a>1){
        int m=(a+b)/2;
        if(Wide(Q)*sq(cosines[N-m].hi)*sq(cosines[beta].hi)<=
           Wide(height_low[k])*sq(cosines[m].lo)*sq(cosines[N-beta].lo))a=m;
        else b=m;
    }
    int l=a;
    a=0;b=N;
    while(b-a>1){
        int m=(a+b)/2;
        if(Wide(Q)*sq(cosines[N-m].lo)*sq(cosines[beta].lo)>=
           Wide(height_high[k])*sq(cosines[m].hi)*sq(cosines[N-beta].hi))b=m;
        else a=m;
    }
    assert(l<=b);
    old={uint16_t(l),uint16_t(b),true};
    return{l,b};
}

// Upper bound on the positive part of -xy.
Long neg(Range x,Range y){
    return max({Long(0),-Long(x.lo)*y.hi,-Long(x.hi)*y.lo});
}

// Lower bound on the positive part of -xy.
Long neglo(Range x,Range y){
 if(x.lo>0&&y.hi<0)return -Long(x.lo)*y.hi;
 if(y.lo>0&&x.hi<0)return -Long(y.lo)*x.hi;
 return 0;
}
Long universal[2*N+1];
// Largest circular distance from zero over an interval of ticks.
int separation(Range u){
 int m=(u.lo%(4*N)+4*N)%(4*N),h=m+u.hi-u.lo;
 if((m<=2*N&&h>=2*N)||h>=6*N)return 2*N;
 int r=h%(4*N);
 return max(min(m,4*N-m),min(r,4*N-r));
}
struct Slot{Range phi,u,v; int w,W;};
using S=array<Range,13>;
constexpr int threshold=100;
constexpr array<int,4> cost={4,3,3,4};

struct Basis {
 Range k,beta,phi;
 Slot s[3],corn[2][4];bool done[2]{};
};
struct State{
 unsigned can=0,good[12]{};
 Basis *v[4]{};
};
struct Data {
 Range theta;
 int p;
 Slot slot(int h,int H,Range phi){
  assert(0<=h && h<=H && H<=Q);
  return{phi,cosine(phi+theta),cosine(phi-theta),ratioQ[h],ratioQ[H]+1};
 }
 bool frame(Basis& B,Range k,Range beta,Range phi){
  int u=height_high[k.hi],l=height_low[k.lo];
  int h1=Long(Q-u)*sq(cosines[beta.hi].lo)/Q2;
  int h2=Long(Q-u)*sq(cosines[N-beta.lo].lo)/Q2;
  if(h1>u||h2>u)return false;
  B.k=k;B.beta=beta;B.phi=phi;
  int H1=(Long(Q-l)*sq(cosines[beta.lo].hi)+Q2-1)/Q2;
  int H2=(Long(Q-l)*sq(cosines[N-beta.hi].hi)+Q2-1)/Q2;
  B.s[0]=slot(l,u,phi);
  B.s[1]=slot(h1,min(H1,u),phi+Range{N+tilt(k.lo,N-beta.hi).lo,N+tilt(k.hi,N-beta.lo).hi});
  B.s[2]=slot(h2,min(H2,u),phi-Range{N+tilt(k.lo,beta.lo).lo,N+tilt(k.hi,beta.hi).hi});
  return true;
 }
 // In relaxed mode we may certify a nonzero inner product of either sign
 // for the direct comparison or an unattenuated same-plane comparison.
 template<bool relaxed=true> bool certain(const Slot&x,const Slot&y){
  Long m=Long(x.w)*y.w;
  if(m>Q2)return true;
  auto delta=x.phi-y.phi;
  int sep=separation(delta);
  if(m>universal[sep])return true;
  // Check direct contact. A height upper bound of Q makes W a sentinel,
  // since at every eligible opposite slot W*other.W exceeds Q squared.
  Long opposite=-Long(Q)*at(sep).lo;
  if(opposite>=m&&(!relaxed||-Long(Q)*cosine(delta).hi<=Long(x.W)*y.W))return false;
  auto sum=x.phi+y.phi,t2=theta+theta;
  // For mixed projections include at least one attenuation by p.
  Long cross=max(neg(x.u,y.v),neg(x.v,y.u));
  if(cross*p>=Q*m){
    Long c=max(0,-min(cosine(delta+t2).lo,cosine(delta-t2).lo)-cosine(sum).lo);
    if(c*p>=2*m)return false;
  }
  // For parallel projections use a direct bound or product-to-sum.
  Long same=max(neg(x.u,y.u),neg(x.v,y.v));
  if(same>=m&&2*m<=opposite-Long(Q)*min(cosine(sum+t2).lo,cosine(sum-t2).lo)){
   // The overshoot alternative needs safety from two steps onward.
   if(!relaxed|| (p*((p*same+Q-1)/Q)>=Q*m))return false;
   Long M=Long(x.W)*y.W;
   if(neg(x.u,y.u)>=m&&neglo(x.u,y.u)<=M)return false;
   if(neg(x.v,y.v)>=m&&neglo(x.v,y.v)<=M)return false;
  }

  return true;
 }
 bool self(const Slot&x){
  return x.w>Q||(sq(x.w)*(threshold-1)>Q2&&(8*sq(x.w)>Q2||Q*sq(x.w)>p*neg(x.u,x.v)));
 }

 // Secondary slot corners for the stronger strict-positivity test.
 Slot* corner(Basis&b,int i){
  if(!i)return b.s;
  Slot* z=b.corn[i-1];
  if(!b.done[i-1]){
   b.done[i-1]=true;
   int t=0;
   auto k=b.k,beta=b.beta,phi=b.phi;
   if(i==2)beta={N-beta.hi,N-beta.lo};
   for(int u:{k.hi,k.lo})for(int y:{beta.hi,beta.lo}){
     int h=Long(Q-height_high[u])*sq(cosines[y].lo)/Q2;
     auto a=tilt(u,N-y);
     Range shift={N+a.lo,N+a.hi};
     z[t++]=slot(h,Q,i==1?phi+shift:phi-shift);
   }
  }
  return z;
 }
 bool better(Basis&b,int i,Basis&c,int j){
   if(certain(b.s[i],c.s[j]))return true;
   if(!i&&!j)return false;
   int m=i?4:1,n=j?4:1;
   Slot*x=corner(b,i),*y=corner(c,j);
   for(int a=0;a<m;a++)for(int u=0;u<n;u++)if(!certain<false>(x[a],y[u]))return false;
   return true;
 }
 // can lists eligible slots. Every good edge survives restriction.
 bool update(State&st,unsigned change){
  unsigned others=st.can;
  for(int i=0;i<4;i++)if(change>>i&1)others&=~(7u<<(3*i));
  for(int f=0;f<4;f++)if(change>>f&1){
    Basis&b=*st.v[f];
    unsigned goals=others;
    for(int i=0;i<3;i++){
     if(!self(b.s[i]))continue;
     int u=f*3+i;
     st.can|=1u<<u;others|=1u<<u;
     for(unsigned y=goals&~st.good[u];y;y&=y-1){
       int v=countr_zero(y);
       if(better(b,i,*st.v[v/3],v%3)){
        st.good[u]|=1u<<v;st.good[v]|=1u<<u;
        // The new edge completes a four-clique iff its common
        // neighbourhood includes an edge.
        unsigned both=st.good[u]&st.good[v];
        for(unsigned x=both;x;x&=x-1)if(st.good[countr_zero(x)]&both)return true;
       }
     }
    }
  }
  return false;
 }
};
int minK[N+1], minB[N+1];
uint64_t nodes=0,passed=0,pruned=0,prefix=0;
int maxdepth=0,shard,shards;

void walk(S t,State st,int depth,int split){
 // Distribute exactly the nodes at depth 16, in depth-first order.
 // Count the common prefix only in shard 0.
 if(depth==16 && int(prefix++ % shards)!=shard)return;
 bool countHere = !shard || depth>=16;
 if(countHere)++nodes;
 maxdepth=max(maxdepth,depth);
 Data d{t[12],cosines[2*t[12].lo].hi};
 unsigned change=split==12?15u:1u<<(split/3);
 // Intersect with consequences of the four leading heights being
 // maximal in their frames and nonincreasing from frame to frame.
 if(split%3==0||split%3==1){
   if(split!=12){
      int d=split/3*3;
      auto b=t[d+1];
      int kmin=max(minK[b.hi],minK[N-b.lo])-1;
      if(t[d].lo<kmin)t[d].lo=kmin;
   }
   for(int i=3;i<12;i+=3)if(t[i].hi>t[i-3].hi)t[i].hi=t[i-3].hi,change|=1u<<(i/3);
   for(int i=6;i>=0;i-=3)if(t[i].lo<t[i+3].lo)t[i].lo=t[i+3].lo,change|=1u<<(i/3);
   for(int i=0;i<12;i+=3){
     if(t[i].lo>t[i].hi){if(countHere)++pruned;return;}
     if(change>>(i/3)&1){
        int m=minB[t[i].hi]-1;
        t[i+1].lo=max(t[i+1].lo,m);t[i+1].hi=min(t[i+1].hi,N-m);
        if(t[i+1].lo>t[i+1].hi){if(countHere)++pruned;return;}
     }
   }
 }
 // A theta split refreshes every basis. The parent stack owns
 // any reused basis for the entire lifetime of this call.
 Basis bb[4];
 for(int i=0;i<4;i++)if(change>>i&1){
   st.v[i]=&bb[i];
   if(!d.frame(bb[i],t[3*i],t[3*i+1],t[3*i+2])){if(countHere)++pruned;return;}
 }
 if(d.update(st,change)){if(countHere)++passed;return;}
 int best=-1,w=0;
 for(int i=0;i<13;i++){
   if(t[i].hi-t[i].lo<=1)continue;
   int c=(t[i].hi-t[i].lo)*cost[i==12?3:i%3];
   if(c>w)w=c,best=i;
 }
 if(best<0){
   cerr<<"unresolved in shard "<<shard<<" at node "<<nodes<<endl;
   for(auto x:t)cerr<<x.lo<<".."<<x.hi<<" ";
   cerr<<endl;throw 1;
 }
 Range r=t[best];int mid=(r.lo+r.hi)/2;
 t[best].hi=mid;walk(t,st,depth+1,best);
 t[best]={mid,r.hi};walk(t,st,depth+1,best);
}
int main(int argc,char**argv){
 if(argc!=3)throw 1;
 shard=stoi(argv[1]);
 shards=stoi(argv[2]);
 assert(0<=shard && shard<shards);
 initialise();
 assert(cosines[N].hi==0);
 // First possibly admissible integer endpoints. For real parameters
 // use one tick less as a safe lower bound.
 for(int i=0;i<=N;i++){
   for(;height_high[minK[i]]*Q2<Long(Q-height_high[minK[i]])*sq(cosines[i].lo);minK[i]++);
   for(;height_high[i]*Q2<Long(Q-height_high[i])*sq(cosines[minB[i]].lo);minB[i]++);
 }
 // Bound cos((pi-delta)/3) cubed using the triple angle formula.
 for(int i=0;i<=2*N;i++){
    Long a=Q/2-1,b=Q;
    Long rhs=-Q2*at(i).lo;
    while(b-a>1){
      Long c=(a+b)/2;
      if(4*c*c*c-3*c*Q2>=rhs)b=c;else a=c;
    }
    universal[i]=(b*b*b+Q-1)/Q;
 }
 S t{Range{0,N},Range{0,N},Range{0,N},Range{0,N},Range{0,N},Range{0,4*N},
     Range{0,N},Range{0,N},Range{0,4*N},Range{0,N},Range{0,N},Range{0,4*N},Range{0,N/2}};
 walk(t,{},0,12);
 cout << shard << " " << prefix << " " << nodes << " "
      << passed << " " << pruned << " " << maxdepth << endl;
}
