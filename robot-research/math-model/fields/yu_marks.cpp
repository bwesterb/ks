#define KS_THREE_MARKS
#include "yu_walk.hpp"

ll many=0,hits=0,growth=0,considered=0;
// Record intersections of complete colourings on old and new
// positions. Three common selections are required.
void terminal(Context& c){
 ++complete;
 m deg2=0,known=P,taken=c.all;
 for(int i=0;i<c.k;++i)if(popcount(c.graph[i])+popcount(coord[c.L[i]].support&P)<3)deg2|=bit(i);
#ifndef KS_EXTRA_BASES
 if(popcount(deg2)>3)return;
#endif
 auto rec=[&](auto& rec,m old,m t,m banned)->void{
   if(popcount(known)+popcount(taken)<3)return;
   int fewest=4;m branch=0;
   for(auto [b,p]:c.basis)if(!(p&old)&&!(b&t)){
      m a=b&~banned;if(!a)return;
      int r=popcount(a);if(r<fewest){fewest=r;branch=a;}
   }
   if(!branch){known&=old;taken&=t;return;}
   each(v,branch){
      rec(rec,old,t|bit(v),banned|c.graph[v]);
      banned|=bit(v);
   }
 };
 for(int z=0;z<24;++z)rec(rec,seeds[z]&P,0,c.blocked[z]);
 if(popcount(known)+popcount(taken)<3)return;
 ++many;
 if(deg2&~taken)return;
 if(++hits<=10){
    cerr<<"MANY "<<P<<" "<<known<<" "<<taken<<" "<<deg2;
    for(int a:c.L){cerr<<" ";for(I x:coord[a].v)cerr<<x<<",";}
    cerr<<endl;
 }
}
// At least one of 'need' is never selected by any extension.
void recurse(List K,int f,m need){
 int k=K.size();
 if(k+1<budget){
    List key=K;sort(key.begin(),key.end());key.push_back(need);
    if(!seen.insert(move(key)).second)return;
 }
 Context c;
 if(!c.init(move(K),f))return;
 ++accepted[k];
 if(c.R==0){terminal(c);return;}
 m avail=0,chosen[24]{};
 for(int z=0;z<24;++z)if(seeds[z]&need){
    c.score=100000;
    if(c.cover(seeds[z]&P,0,c.blocked[z])){avail|=bit(z);chosen[z]=c.selected;}
 }
 // A witness selecting some possible missing old positions
 // must fail whenever one of these positions is the missing one.
 while(avail){
    int best=0,b=-1;
    each(z,avail)if(seeds[z]&need){
       int v=100*popcount(need&seeds[z])+2*popcount(P&seeds[z])-popcount(chosen[z]);
       if(v>best){best=v;b=z;}
    }
    if(b<0)break;
    c.chosen=P&seeds[b];c.selected=chosen[b];
    auto opts=Search(c).get();
    if(opts.empty())++stops[k];
    for(const auto& add:opts){
       List next=c.L;
       next.insert(next.end(),add.begin(),add.end());
       recurse(move(next),f,need&c.chosen);
    }
    need&=~c.chosen;avail^=bit(b);
 }
 if(!need)return;
 // If the current set already omits a required old label
 // from every colouring, use the generation hypothesis.
 ++growth;
 const List& L=c.L;
 auto use=[&](int a,int b){
    List K=L;
    if(!in(L,a))K.push_back(a);
    if(!in(L,b))K.push_back(b);
    if(K.size()==L.size()||int(K.size())>budget)return;
    ++considered;recurse(move(K),f,need);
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
 int f=L.size();
 ++initial[f];
 seen.clear();recurse(move(L),f,P);
}
void report(){
 cout<<" "<<growth<<" "<<many<<" "<<hits<<" "<<considered;
 assert(!many);
}
