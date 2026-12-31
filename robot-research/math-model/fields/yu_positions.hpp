#pragma once
// Shared placement and support generator for the Yu–Oh searches.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <deque>
#include <cstdlib>
#include <string>
#include <iostream>
#include <map>
#include <limits>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using m=uint32_t;
using I=int64_t;
using W=__int128_t;
constexpr m bit(int i){return m(1)<<i;}
constexpr m Y=bit(13)-1,Z=bit(25)-1,C=Z^Y;
#define each(i,S) for(m _##i=(S); _##i; _##i&=_##i-1) if(int i=countr_zero(_##i); true)
#ifdef KS_COORDINATES_ONLY
constexpr int Kmax=14;
#else
constexpr int Kmax=10;
#endif
int n;
m full,adj[Kmax],M[Kmax],T[Kmax];
int nt;
using V=array<I,3>;
struct Meta{V v;m support;vector<m> options[3];array<int,24> image{};bool ready=false;};
deque<Meta> coord;
map<V,int> id;
using Perm=array<int,3>;
vector<Perm> perms;
int perm25[24][25];
vector<int> D,D0;
set<array<int,3>> ck;
m seeds[24];
V normalize(V v){
    I a=gcd(gcd(v[0],v[1]),v[2]);
    assert(a);
    if(*(find_if(v.begin(),v.end(),[](I u){return u;}))<0)a=-a;
    for(auto& u:v)u/=a;
    return v;
}
W dot(V u,V v){return W(u[0])*v[0]+W(u[1])*v[1]+W(u[2])*v[2];}
// Intern a rational direction. For a new ray outside Z retain each
// possible actual support set, indexed by min(2, number of supports).
int put(V v){
    int i=id.size();
    auto [it,b]=id.try_emplace(v,i);
    if(!b)return it->second;
    coord.emplace_back();
    auto& a=coord.back();a.v=v;
    if(i<25)return i;
    for(int j=0;j<25;++j)if(!dot(v,coord[j].v))a.support|=bit(j);
    m base=a.support&Y,top=a.support&C;
    for(m x=top;;x=(x-1)&top){
       m u=x|base;
       int t=min(2,popcount(u));
       a.options[t].push_back(u);
       if(!x)break;
    }
    return i;
}
int cross_at(int i,int j){
    auto a=coord[i].v,b=coord[j].v;
    V v;
    for(int l=0;l<3;++l){
       int u=(l+1)%3,r=(l+2)%3;
       W w=W(a[u])*b[r]-W(a[r])*b[u];
       assert(-(W(1)<<62)<w&&w<(W(1)<<62));
       v[l]=I(w);
    }
    return put(normalize(v));
}
V moved(V v,Perm p){
    V r;for(int i=0;i<3;++i)r[i]=p[i]>0?v[p[i]-1]:-v[-p[i]-1];return normalize(r);
}
// Signed coordinate permutations on the interned positions.
void ready(int i){
    auto& a=coord[i];
    if(a.ready)return;
    for(int j=0;j<24;++j)a.image[j]=put(moved(a.v,perms[j]));
    a.ready=true;
}
void init(){
    for(int j=0;j<25;++j){
       V v;cin>>v[0]>>v[1]>>v[2];
       assert(cin&&v==normalize(v));int u=put(v);assert(u==j);
    }
    for(m& x:seeds)cin>>x;
    Perm p{1,2,3};
    do{
       for(int a:{1,-1})for(int b:{1,-1})perms.push_back({p[0],a*p[1],b*p[2]});
    }while(next_permutation(p.begin(),p.end()));
    for(int j=0;j<24;++j)for(int i=0;i<25;++i)
       perm25[j][i]=id.at(moved(coord[i].v,perms[j]));
    set<int> all;
    for(int i=0;i<25;++i)for(int j=0;j<i;++j){
       int d=cross_at(i,j);
       if(d>=25)all.insert(d);
    }
    assert(all.size()==72);
    D.assign(all.begin(),all.end());
    for(int a:D){
       ready(a);
       if(a==*min_element(coord[a].image.begin(),coord[a].image.end()))D0.push_back(a);
    }
    assert(D0.size()==4);
    for(Perm p:perms){
       int a=id.at(moved({1,-2,0},p)),b=id.at(moved({2,1,0},p));
       if(a>b)swap(a,b);
       ck.insert({a,b,int((coord[a].support|coord[b].support)&C)});
    }
    assert(ck.size()==6);
}
int pos[Kmax],order[Kmax],kind[Kmax];
m support[Kmax];
long long attempted,nodes,skipped,structures;
int generated;

#ifndef KS_COORDINATES_ONLY
// The caller supplies four hooks to restrict the search and use its leaves.
bool use_pattern();
bool use_types();
bool affordable(m req);
void finish(m done,m req,m ban);

// At least two earlier neighbours determine the next direction.
void place(int h,m done,m req,m ban){
    ++nodes;
    if(!affordable(req))return;
    if(h==generated){finish(done,req,ban);return;}
    int v=order[h],t=kind[v];
    m known=done&adj[v];
    auto visit=[&](int a,m fixed=0){
       if(a<25)return;
       const auto& z=coord[a];
       each(i,done){
          if(pos[i]==a||bool(known&bit(i))!=!dot(z.v,coord[pos[i]].v))return;
       }
       for(m s:z.options[t]){
          if(fixed&&s!=fixed)continue;
          if((s&ban)||((z.support^s)&req))continue;
          bool ok=true;
          each(i,known)if(bool(s&support[i])!=bool(M[v]&bit(i))){ok=false;break;}
          if(!ok)continue;
          pos[v]=a;support[v]=s;
          place(h+1,done|bit(v),req|(s&C),ban|(z.support^s));
       }
    };
    if(!known){
       assert(t==2);
       for(int a:(h?D:D0))visit(a);
    }else if(has_single_bit(known)){
       int j=countr_zero(known),b=pos[j];
       if(t==1){
          m allowed=M[v]&known?support[j]:(Z&~support[j]);
          each(p,allowed&~ban)visit(cross_at(b,p),bit(p));
       }else{
          assert(t==2);
          for(int a:D)if(!dot(coord[a].v,coord[b].v))visit(a);
       }
    }else{
       int i=countr_zero(known),j=countr_zero(known^bit(i));
       visit(cross_at(pos[i],pos[j]));
    }
}
// Try the three support counts, with 2 denoting at least two.
// A successful order is enough, since positions are never deleted.
void type(int count){
    if(count<n){
       int d=popcount(M[count]);
       for(int t=min(d,2);t<=2;++t){kind[count]=t;type(count+1);}
       return;
    }
    m done=0;generated=n;
    for(int h=0;h<n;++h){
       int best=-1;
       each(i,full^done){
          int d=popcount(adj[i]&done);
          if(d+kind[i]<2)continue;
          int cost=d>=2?4:(M[i]&done)?3:d?2:1;
          int score=100*cost+10*kind[i]+popcount(adj[i]);
          if(score>best){best=score;order[h]=i;}
       }
       if(best<0){
          generated=h;
          int l=h;each(i,full^done)order[l++]=i;
          break;
       }
       done|=bit(order[h]);
    }
    if(!use_types())return;
    ++structures;
    place(0,0,0,0);
}
// Pad each graph from the generator with isolated vertices.
void graphs(const string& s){
    int k=s[0]-63;
    if(k>n)return;
    int b=0;
    fill_n(adj,n,0);nt=0;
    for(int j=0;j<k;++j)for(int i=0;i<j;++i,++b){
       if(!((s[1+b/6]-63)&bit(5-b%6)))continue;
       each(t,adj[i]&adj[j])T[nt++]=bit(i)|bit(j)|bit(t);
       adj[i]|=bit(j);adj[j]|=bit(i);
    }
    vector<pair<int,int>> eligible;
    for(int i=0;i<n;++i)each(j,adj[i]&(bit(i)-1))if(!(adj[i]&adj[j]))eligible.emplace_back(i,j);
    for(m x=0;x<bit(eligible.size());++x)if(nt+popcount(x)>=2){
       fill_n(M,n,0);
       each(j,x){
          auto [a,b]=eligible[j];M[a]|=bit(b);M[b]|=bit(a);
       }
       if(use_pattern())type(0);
    }
}

#endif
