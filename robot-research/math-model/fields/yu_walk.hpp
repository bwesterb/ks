// Common projection-path checker for 049zq and 049zr.
#pragma once
#define KS_COORDINATES_ONLY
#include "yu_positions.hpp"
#include <ctime>
using List=vector<int>;
using Options=vector<List>;
using Triple=array<int,3>;
using ll=long long;
#ifdef KS_THREE_MARKS
constexpr bool marks=true;
#else
constexpr bool marks=false;
#endif
vector<Triple> allF,F;
int Wlim;
m P;
int budget;
ll initial[19],visits[19],extensions[19],paths[19],options[19],accepted[19],stops[19];
ll complete,wrong,skck,stale,fullW;
bool in(const List& L,int x){return find(L.begin(),L.end(),x)!=L.end();}
void clean(List& L){sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());}
V crossV(V a,V b){
 V v;
 for(int l=0;l<3;++l){
   int u=(l+1)%3,r=(l+2)%3;
   W z=W(a[u])*b[r]-W(a[r])*b[u];
   assert(-(W(1)<<62)<z&&z<(W(1)<<62));v[l]=I(z);
 }
 return normalize(v);
}
// All 88 rational outside triangles with one old neighbour per slot.
// W also includes the 72 double supports and all mates at old poles.
void setup(){
 init();
 int r;cin>>r;assert(r==88);
 set<int> seeds(D.begin(),D.end());
 while(r--){
    Triple f;
    for(int& i:f){
       V v;cin>>v[0]>>v[1]>>v[2];
       assert(v==normalize(v));i=put(v);assert(i>=25);
       seeds.insert(i);
    }
    allF.push_back(f);
 }
 for(int a:D)for(I t:coord[a].v)assert(abs(t)<=5);
 for(int a:seeds)each(p,coord[a].support)cross_at(a,p);
 Wlim=coord.size();assert(Wlim==25+468);
 for(int a=25;a<Wlim;++a)each(p,coord[a].support){
    int r=cross_at(a,p);assert(25<=r&&r<Wlim);
 }
}
// K is the list of confirmed positions. Its first nf positions
// form the union of all triangles in the additional rays.
struct Context{
 List L;
 int nf,R,k;
 m graph[19]{},used[19]{};
 V v[19];
 m all,blocked[24]{};
 struct Requirement{m members; m pole;};
 vector<Requirement> basis;
 bool allW;
 int score=100000;
 m chosen=0,selected=0;
 void choose(m old,m t){
   int prior=popcount(P&~old);
   int f=prior+popcount(t)*2;
   if(f<score){score=f;chosen=old;selected=t;}
 }
 // Find an independent selection meeting the remaining clauses.
 bool cover(m old,m t,m banned){
   int fewest=4;
   m branch=0;
   for(auto [b,p]:basis)if(!(p&old)&&!(b&t)){
      m a=b&~banned;
      if(!a)return false;
      int r=popcount(a);
      if(r<fewest){fewest=r;branch=a;}
   }
   if(!branch){choose(old,t);return true;}
   each(v,branch){
      if(cover(old,t|bit(v),banned|graph[v]))return true;
      banned|=bit(v);
   }
   return false;
 }
 bool init(List K,int f){
   L=move(K);k=L.size();nf=f;R=budget-k;assert(R>=0&&R<=17);
   allW=L.empty()||*max_element(L.begin(),L.end())<Wlim;
   if(!marks&&allW&&R<2){++fullW;return false;}
   ++visits[k];
   for(auto [x,y,s]:ck)if((s&~P)==0&&in(L,x)&&in(L,y)){++skck;return false;}
   all=bit(k)-1;
   for(int i=0;i<k;++i){
      int a=L[i];v[i]=coord[a].v;m support=P&coord[a].support;
      assert(support||i<nf);
      for(int j=0;j<i;++j)if(!dot(v[i],v[j])){
         m b=bit(i)|bit(j);
         m p=support&coord[L[j]].support;
         if(p){
            used[i]|=p;used[j]|=p;
            basis.push_back({b,p});
         }
         m tri=graph[i]&graph[j];
         if(tri){
            if(i>=nf){++wrong;return false;}
            basis.push_back({b|tri,0});
         }
         graph[i]|=bit(j);graph[j]|=bit(i);
      }
   }
   #ifndef KS_EXTRA_BASES
   if(!marks&&!R)for(int i=0;i<k;++i)
      if(popcount(graph[i])+popcount(coord[L[i]].support&P)<3){++stale;return false;}
   #endif
   for(int z=0;z<24;++z)
     for(int i=0;i<k;++i)
       if(coord[L[i]].support&P&seeds[z])blocked[z]|=bit(i);
   for(int z=0;z<24;++z){
     if(cover(P&seeds[z],0,blocked[z])&&R<=4)return true;
   }
   if(score==100000){
      cerr<<"HIT "<<P;
      for(int a:L){cerr<<" ";for(I x:coord[a].v)cerr<<x<<",";}
      cerr<<endl;abort();
   }
   return true;
 }
};
// An option is a set of positions required by a conflict path.
// The first 'known' sources are selected, the rest optional.
struct Search{
 Context& A;
 int k,R;
 V source[80],extra[20],selected[20],prev[20];
 bool forced[80]{};
 int known=0,d=0;
 m poles;
 Options lists;
 Search(Context& a):A(a),k(A.k),R(A.R){}
 bool old(V v){
   for(I x:v)if(abs(x)>2)return false;
   auto f=id.find(v);
   return f!=id.end()&&f->second<25;
 }
 bool knownV(V v){
   if(old(v))return true;
   for(int a=0;a<k;++a)if(A.v[a]==v)return true;
   return false;
 }
 void add(int u,int s=-1){
    List b;
    for(int i=0;i<u;++i)b.push_back(put(extra[i]));
    if(s>=0)b.push_back(put(source[s]));
    clean(b);
    if((int)b.size()>R)return;
    if(!marks&&A.allW&&b.back()<Wlim&&R-(int)b.size()<2)return;
    ++options[k];lists.push_back(move(b));
 }
 bool collision(V v,int u,int l){
    for(int i=0;i<known;++i)
       if(!dot(v,source[i])){add(u);return true;}
    for(int i=0;i<l;++i)
       if(!dot(v,selected[i])){add(u);return true;}
    for(int i=known;i<d;++i)if(!forced[i]&&!dot(v,source[i]))add(u,i);
    return false;
 }
 // extra holds all distinct positions on the path, including
 // the root if optional. Only the last selection may repeat an
 // earlier blocked endpoint. retry tracks possible repeat poles.
 void walk(int l,int u,m retry=0){
   ++paths[k];
   if(u>=R||(u+1==R&&l<2))return;
   V z=selected[l];
   each(p,u+1==R?retry:poles){
      V w=coord[p].v;
      if(!dot(z,w))continue;
      if(l>0&&!dot(w,prev[l]))continue;
      V x=crossV(z,w);
      if(l&&any_of(source,source+known,[&](V t){return !dot(t,x);}))continue;
      if(knownV(x)||find(extra,extra+u,x)!=extra+u)continue;
      V y=crossV(x,w);
      if(knownV(y))continue;
      if(find(selected,selected+l+1,y)!=selected+l+1)continue;
      bool repeat=find(extra,extra+u,y)!=extra+u;
      if(!repeat&&u+2>R)continue;
      int nu=u+2-repeat;
      extra[u]=x;extra[u+1]=y;
      if(collision(y,nu,l+1))continue;
      assert(!repeat);
      if(nu<R){
         m next=retry;
         if(abs(x[0])<=5&&abs(x[1])<=5&&abs(x[2])<=5){
            auto r=id.find(x);if(r!=id.end())next|=coord[r->second].support&poles&~bit(p);
         }
         if(nu+1==R&&!next)continue;
         prev[l+1]=w;selected[l+1]=y;walk(l+1,nu,next);
      }
   }
 }
 // First handle direct conflicts among sources. A single
 // optional position which already conflicts with a mandatory
 // one can be included as an option and then skipped.
 Options get(){
   ++extensions[k];
   poles=P&~A.chosen;
   each(i,A.chosen)source[d++]=coord[i].v;
   each(i,A.selected)source[d++]=A.v[i];
   known=d;
   each(i,A.all&~A.selected){
       m s=coord[A.L[i]].support&poles&~A.used[i];
       each(p,s){
          int r=cross_at(A.L[i],p);assert(25<=r&&(!A.allW||r<Wlim));
          V v=coord[r].v;
          if(find(source+known,source+d,v)==source+d){assert(d<80);source[d++]=v;}
       }
   }
   for(int i=known;i<d;++i){
      for(int j=0;j<i;++j)if(!dot(source[i],source[j])){
         if(j<known){
            extra[0]=source[i];add(1);forced[i]=true;break;
         }
         if(!forced[j]&&R>=2){
            extra[0]=source[i];extra[1]=source[j];add(2);
         }
      }
   }
   for(int i=0;i<d;++i)if(!forced[i]){
      extra[0]=selected[0]=source[i];
      walk(0,i>=known);
   }
   sort(lists.begin(),lists.end());
   lists.erase(unique(lists.begin(),lists.end()),lists.end());
   return move(lists);
 }
};
struct Hash{
 size_t operator()(const List& L)const{
   size_t r=L.size();
   for(int a:L)r=(r*1123571611+size_t(a))^(r>>23);
   return r;
 }
};
unordered_set<List,Hash> seen;

// Use all distinct unions of admissible triangles up to the
// position bound. The caller implements the subsequent tests.
void begin_set(List K);
set<List> unions;
void full_roots(List L,int j){
 if(unions.insert(L).second)begin_set(L);
 for(int i=j;i<(int)F.size();++i){
    List h=L;
    for(int a:F[i])if(!in(h,a))h.push_back(a);
    if(h.size()==L.size()||(int)h.size()>budget)continue;
    if(!marks&&(int)h.size()>budget-2&&*max_element(h.begin(),h.end())<Wlim)continue;
    sort(h.begin(),h.end());full_roots(move(h),i+1);
 }
}
ll total(ll* a){return accumulate(a,a+19,0LL);}
void report();
#ifndef KS_EXTRA_BASES
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);setup();
 int c=argc>1?atoi(argv[1]):4;
 int index=argc>2?atoi(argv[2]):-1;
 assert(marks?(4<=c&&c<=5):(1<=c&&c<=8));
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;if(index>=0&&j!=index)continue;
    P=Y|(C0<<13);budget=(marks?15:18)-c;
    F.clear();unions.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    clock_t tt=clock();
    full_roots({},0);
    cout<<c<<" "<<j<<" "<<C0<<" "<<F.size()<<" "<<total(initial)<<" "<<total(visits)
        <<" "<<total(extensions)<<" "<<total(paths)<<" "<<total(options)<<" "<<complete;
    report();
    cout<<" "<<wrong<<" "<<skck<<" "<<stale
        <<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
}
#endif
