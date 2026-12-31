#include "yu_walk.hpp"

// At most eleven positions remain. Branch on all options for
// one tentative colouring of the confirmed rays.
void recurse(List K,int f){
 int k=K.size();
 if(k+1<budget){
    List key=K;sort(key.begin(),key.end());
    if(!seen.insert(move(key)).second)return;
 }
 Context c;
 if(!c.init(move(K),f))return;
 ++accepted[k];
 if(c.R==0){++complete;return;}
 Options opts=Search(c).get();
 if(opts.empty()){++stops[k];return;}
 for(const auto& add:opts){
    List next=c.L;
    next.insert(next.end(),add.begin(),add.end());
    recurse(move(next),f);
 }
}
void start(List K,int f){
 int k=K.size();
 ++initial[k];
 seen.clear();recurse(move(K),f);
}
set<List> grown;
// Before the eleven-ray test, take one more pair whenever
// a remaining position has two old supports or touches L.
// The disconnected alternative is handled by the pole counts.
void grow(List L,int f){
 int k=L.size();
 if(k+11>=budget){start(move(L),f);return;}
 Context x;
 if(!x.init(L,f))return;
 if(k&&(budget-k)%2==0){
   int pairs=(budget-k)/2;assert(pairs==6||pairs==7);
   m used[25]{},live=0;
   for(int z=0;z<24;++z)
      if(x.cover(P&seeds[z],0,x.blocked[z])){
         live|=bit(z);each(i,seeds[z]&P)used[i]|=bit(z);
      }
   m absent=0;each(i,P)if(!used[i])absent|=bit(i);
   if(absent){cerr<<"omitted "<<P<<" "<<absent<<" "<<k<<endl;abort();}
   if(pairs==7){
      // A repeated pole or two jointly selected poles eliminate
      // at least two pairs. The remaining case would require
      // seven mutually disjoint nonempty sets of old choices.
      auto query=[&](auto& query,m avail,int need,m old)->bool{
         if(!need)return true;
         each(i,avail)if(!(used[i]&old)){
            if(query(query,avail&(bit(i)-1),need-1,old|used[i]))return true;
         }
         return false;
      };
      if(query(query,P,7,0)){cerr<<"seven "<<P<<" "<<live<<" "<<k<<endl;abort();}
   }
 }
 auto use=[&](int a,int b){
    List K=L;
    if(!in(L,a))K.push_back(a);
    if(!in(L,b))K.push_back(b);
    if(K.size()==L.size())return;
    List key=K;sort(key.begin(),key.end());
    if(grown.insert(key).second)grow(move(K),f);
 };
 for(int a:D)if(popcount(coord[a].support&P)>=2&&!in(L,a))
    each(p,coord[a].support&P)use(a,cross_at(a,p));
 for(int v:L)each(p,P){
    int a=cross_at(v,p);
    if(a<25||in(L,a)||popcount(coord[a].support&P)>=2)continue;
    int b=cross_at(a,p);if(b<25)continue;
    use(a,b);
 }
}
void begin_set(List L){
 grown.clear();grow(L,L.size());
}
void report(){cout<<" "<<fullW;}
