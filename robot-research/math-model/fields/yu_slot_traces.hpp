// Projection traces for 049zu and 049zv. All coordinates represent real rays.
#pragma once
#define KS_EXTRA_BASES
#ifdef KS_SLOT_MARKS
#include "yu_marks.cpp"
#else
#include "yu_walk.cpp"
#endif
#include <cmath>

using Pairs=array<m,25>;
Pairs eligible;
ll splits=0,misses=0,runs=0,starts=0,hitSources=0;
ll checks[20]{},work[20]{};
bool small(V v,I M){return abs(v[0])<=M&&abs(v[1])<=M&&abs(v[2])<=M;}
bool oldV(V v){if(!small(v,2))return false;auto a=id.find(v);return a!=id.end()&&a->second<25;}
bool simple(V v,int p){
 if(!small(v,5))return true;
 auto a=id.find(v);
 return a==id.end()||(a->second>=25&&(coord[a->second].support&P)==bit(p));
}
size_t hashV(V v){
   size_t u=size_t(v[0])*0x9E3779B97F4A7C15ULL ^ size_t(v[1])*0xBF58476D1CE4E5B9ULL ^ size_t(v[2])*0x94D049BB133111EBULL;
   return u^(u>>32);
}
// A possible conflict. v is a reachable selection, or the
// proposed y in a self conflict. add is a list of positions
// which the proposed extension has to contain. Distinct bits
// of mask give only a lower bound on the size of that list.
struct Trace{
 V v;
 V add[10]{};
 uint64_t mask=0;
 int n;
 Trace(V a,const V* w,int sz):v(a),n(sz){
    assert(0<=n&&n<=9);copy_n(w,n,add);
    for(int i=0;i<n;++i)mask|=uint64_t(1)<<(hashV(add[i])&63);
 }
 bool has(V a)const{return find(add,add+n,a)!=add+n;}
 bool operator<(const Trace& u)const{
   if(n!=u.n)return n<u.n;
   if(v!=u.v)return v<u.v;
   return lexicographical_compare(add,add+n,u.add,u.add+n);
 }
 bool operator==(const Trace& u)const{
   return v==u.v&&n==u.n&&equal(add,add+n,u.add);
 }
};
ll selfTry[20]{},selfTests[20]{},selfKeep[20]{};
vector<Trace> self[25][24];
m hitOld[25]{};
// sel[j].a and sel[j].b give the two coefficients of the
// homogeneous linear parametrisation of selection j.
struct SelfPaths{
 struct Pair{V a,b;};
 Pair sel[6];
 int pole[6]{};
 V v[6];
 V project(V a,V b){
   I s=dot(b,b),t=dot(a,b);
   return {s*a[0]-t*b[0],s*a[1]-t*b[1],s*a[2]-t*b[2]};
 }
 V mix(Pair u,I a,I b){
   return V{u.a[0]*a+u.b[0]*b,u.a[1]*a+u.b[1]*b,u.a[2]*a+u.b[2]*b};
 }
 // In the quadratic solve, keep the point at infinity too.
 void emit(I a,I b,int l,m old,int rep=-1){
    assert(a||b);++selfTests[l];
    V y=normalize(mix(sel[0],a,b));
    if(!simple(y,pole[0]))return;
    V U[10],t=y;int n=0;
    for(int i=1;i<=l;++i){
       V h=v[i];if(!dot(h,t)||h==t)return;
       V x=crossV(h,t);t=crossV(x,h);
       if(x==y||t==y||find(U,U+n,x)!=U+n)return;
       if(oldV(x)||oldV(t))return;
       U[n++]=x;
       bool dup=find(U,U+n,t)!=U+n;
       if(dup&&(i<l||i<3))return;
       if(!dup)U[n++]=t;
    }
    if(rep>=0&&t!=U[2*rep-2])return;
    if(n>budget-5)return;
    ++selfKeep[l];sort(U,U+n);
    each(z,old)self[pole[0]][z].emplace_back(y,U,n);
 }
 void solve(Pair u,Pair w,int l,m r){
    ++selfTry[l];I A=dot(u.a,w.a),B=dot(u.a,w.b)+dot(u.b,w.a),C=dot(u.b,w.b);
    if(!A){
       assert(B||C);emit(1,0,l,r);
       if(B)emit(-C,B,l,r);
       return;
    }
    I d=B*B-4*A*C;if(d<0)return;
    I t=sqrt((long double)d);
    while(t*t>d)--t;
    while((t+1)*(t+1)<=d)++t;
    if(t*t!=d)return;
    emit(-B+t,2*A,l,r);
    if(t)emit(-B-t,2*A,l,r);
 }
 void walk(int k,m old){
    auto u=sel[k];
    if(k==4){
      if(budget<14)return;
      // Only a repeated terminal can fit at length five.
      each(i,P&~bit(pole[4])){
         V s=coord[i].v;
         m r=old&~hitOld[i];
         if(!r||!dot(s,v[4]))continue;
         v[5]=s;pole[5]=i;
         for(int j=1;j<=3;++j)if(pole[j]!=i){
           // x_j occurs again as selection 5. Thus it is
           // the common normal of its own pole and pole 5.
           ++selfTry[5];V d=crossV(v[j],s);
           I a=dot(sel[j-1].b,d),b=-dot(sel[j-1].a,d);
           assert(a||b);
           if(!dot(mix(u,a,b),crossV(s,d)))emit(a,b,5,r,j);
         }
      }
      return;
    }
    int l=k+1;
    each(i,P&~bit(pole[k])){
       V s=coord[i].v;m r=old&~hitOld[i];
       if(!r||!dot(s,v[k]))continue;
       v[l]=s;pole[l]=i;
       Pair w={project(u.a,s),project(u.b,s)};sel[l]=w;
       for(int j=0;j<k;++j)solve(sel[j],w,l,r);
       if(2*l+1<=budget-5)walk(l,r);
    }
 }
 void generate(){
    for(int z=0;z<24;++z)each(i,seeds[z])hitOld[i]|=bit(z);
    each(i,P){
       int a=cross_at(i,i?0:8),b=cross_at(i,a);
       pole[0]=i;v[0]=coord[i].v;sel[0]={coord[a].v,coord[b].v};
       for(auto& L:self[i])L.clear();
       if(budget>=8)walk(0,(bit(24)-1)&~hitOld[i]);
       for(auto& L:self[i]){sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());}
    }
 }
};
// Augment the ordinary path search with every reachable selection.
struct Symbolic:Search{
 vector<Trace>& events;
 Symbolic(Context& c,vector<Trace>& h):Search(c),events(h){R-=3;}
 void walk(int l,int u,m retry=0){
   ++paths[k];
   int old=popcount(A.chosen);
   if(u<=R&&find(source,source+old,selected[l])==source+old)
      events.emplace_back(selected[l],extra,u);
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
      if(nu<=R){
         m next=retry;
         if(abs(x[0])<=5&&abs(x[1])<=5&&abs(x[2])<=5){
            auto r=id.find(x);if(r!=id.end())next|=coord[r->second].support&poles&~bit(p);
         }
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
struct Evidence{
 V y;
 const Trace* t;
 int next;
};
struct Lookup{
 bool done=false;
 vector<int> buckets;
 vector<Evidence> entries;
 size_t size(){return entries.size();}
 bool empty(){return entries.empty();}
 int& head(V y){return buckets[hashV(y)&(buckets.size()-1)];}
 void finish(){
   buckets.resize(bit_ceil(entries.size()*2),-1);
   for(int i=0;i<(int)entries.size();++i){
      auto& h=head(entries[i].y);entries[i].next=h;h=i;
   }
 }
};
struct Oriented{
 vector<Trace> paths;
 Options options;
 Pairs labels{};
};

// For r=0,1 check whether the unsupported member of the basis
// can have a third neighbour. Every ordinary position added by
// a trace has a mate already in the list, so an additional mate
// of that position requires a second old support.
bool contact(Context& c,V x,const V* w,int u,int r){
 if(r>=2)return true;
 auto near=[&](V v,m poles){
    if(!dot(x,v))return true;
    if(r)each(p,poles)if(!dot(x,crossV(v,coord[p].v)))return true;
    return false;
 };
 for(int i=0;i<c.k;++i)if(near(c.v[i],coord[c.L[i]].support&P&~c.used[i]))return true;
 for(int i=0;i<u;++i){
    m poles=0;
    if(r&&small(w[i],5)){
       auto a=id.find(w[i]);
       if(a!=id.end())poles=P&coord[a->second].support;
    }
    if(near(w[i],poles))return true;
 }
 return false;
}
