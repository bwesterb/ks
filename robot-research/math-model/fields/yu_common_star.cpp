#include "yu_slot_traces.hpp"
ll stages[20]{},freeStages[20]{},fullStages[20]{},forceStages[20]{},retryStages[20]{};
ll tries[20]{},reps[20]{},optionsBy[20]{},moreCalls[20]{},callsB=0;
ll roots[20]{};
bool unsupported(V x){each(p,P)if(!dot(x,coord[p].v))return false;return true;}
void trim(int keep){
 while((int)coord.size()>keep){
    id.erase(coord.back().v);coord.pop_back();
 }
}
ll fanCalls[20]{},extensionsFan[20]{},growFan[20]{},newRoots;
struct Fan{
 int z;
 vector<pair<int,int>> pairs;
 set<List> states;
 // Promote a known member by putting it in the first nf slots.
 void add(List& K,int& nf,int a){
   auto t=find(K.begin(),K.end(),a);
   int index=t-K.begin();
   if(index<nf)return;
   if(t==K.end())K.push_back(a);
   swap(K[index],K[nf++]);
 }
 void rest(List K,int nf,int unsupportedCount){
   int r=budget-K.size();
   if(r<0)return;
   List key=K;sort(key.begin(),key.end());
   if(!states.insert(move(key)).second)return;
   ++fanCalls[r];
   if(unsupportedCount>=2){
      ++extensionsFan[r];seen.clear();recurse(K,nf);
   }
   if(r<2)return;
   int keep=coord.size();
   for(int v:K)if(z!=v&&dot(coord[z].v,coord[v].v)){
      int x=cross_at(z,v);if(x<25||(coord[x].support&P)||in(K,x))continue;
      int y=cross_at(z,x);if(y<25||(coord[y].support&P)||in(K,y))continue;
      List L=K;int f=nf;add(L,f,x);add(L,f,y);
      rest(move(L),f,unsupportedCount+2);
   }
   if(r>=3){
      auto use=[&](int a,int b){
         if(a<25||b<25||in(K,a))return;
         if(r==3&&!in(K,b))return;
         ++growFan[r];
         List L=K;L.push_back(a);if(!in(K,b))L.push_back(b);
         rest(move(L),nf,unsupportedCount);
      };
      for(int a:D)if(popcount(coord[a].support&P)>=2&&!in(K,a))
         each(p,coord[a].support&P)use(a,cross_at(a,p));
      for(int v:K)each(p,P){
         int a=cross_at(v,p);
         if(a<25||in(K,a)||popcount(coord[a].support&P)>=2)continue;
         use(a,cross_at(a,p));
      }
   }
 }
 void choose(List K,int nf,int count,int j){
   rest(K,nf,count);
   for(;j<(int)pairs.size();++j){
      auto [x,y]=pairs[j];
      if(int(K.size())+1+!in(K,y)>budget)continue;
      List L=K;int f=nf;add(L,f,x);add(L,f,y);
      choose(move(L),f,count+1,j+1);
   }
 }
 void run(List K,int nf,int a){
    z=a;int keep=coord.size();
    add(K,nf,z);
    each(p,P)if(dot(coord[z].v,coord[p].v)){
       int y=cross_at(z,p);if(y<25)continue;
       int x=cross_at(z,y);if(x<25||(coord[x].support&P))continue;
       pairs.emplace_back(x,y);
    }
    sort(pairs.begin(),pairs.end());pairs.erase(unique(pairs.begin(),pairs.end()),pairs.end());
    choose(move(K),nf,0,0);
    trim(keep);
 }
};
struct Fixed{
 Context c;
 int f=0,room=0;
 int zi,code;
 V z;
 void use(List add){
    List K=c.L;
    for(int i:add)if(!in(K,i))K.push_back(i);
    if(K.size()==c.L.size()||(int)K.size()>budget-2)return;
    ++moreCalls[room];
    Fixed().run(move(K),f,zi);
 }
 void run(List K,int nf,int j){
   ++callsB;
   f=nf;room=budget-2-K.size();assert(0<=room&&room<=11);
   zi=j;code=K[zi];z=coord[code].v;++stages[room];
   if(!c.init(move(K),f))return;
   c.allW=false;

   int best=100000;
   m c0=0,t0=0;
   for(int a=0;a<24;++a)if(!(c.blocked[a]&bit(zi))){
      m s=P&seeds[a];c.score=100000;
      if(c.cover(s,bit(zi),c.blocked[a]|c.graph[zi])&&c.score<best){
         best=c.score;c0=s;t0=c.selected;
         if(room<5)break;
      }
   }
   if(c0){
      ++fullStages[room];
      if(!room)return;
      c.chosen=c0;c.selected=t0;
      Search S(c);S.R=room;
      auto opts=S.get();
      for(auto& add:opts)use(add);
      return;
   }
   ++freeStages[room];
   Fan().run(c.L,f,code);
 }
};
// The remaining case. z has just one support p, and if
// z's mate is present, it too has only that support.
// Neither occurs in the rest of the pure bases.
ll aRoots[20]{},aVisits[20]{},aContacts[20]{},aMiss[20]{},aReady[20]{};
struct Unfixed{
 Context c;
 int f=0,room=0;
 void attempt(V z,const Trace& t,const Trace* b=nullptr){
   if(t.n>room||find(c.v,c.v+c.k,z)!=c.v+c.k||t.has(z)||(b&&b->has(z)))return;
   V U[10];int u=t.n;copy_n(t.add,u,U);
   if(b)for(int i=0;i<b->n;++i)if(!t.has(b->add[i])){
      if(u==room)return;
      U[u++]=b->add[i];
   }
   ++aReady[room];int keep=coord.size();
   List K=c.L;int j=K.size();K.push_back(put(z));
   for(int i=0;i<u;++i)K.push_back(put(U[i]));
   Fixed().run(move(K),f,j);
   trim(keep);
 }
 void more(List add,m labels){
    List K=c.L;
    for(int i:add)if(!in(K,i))K.push_back(i);
    if(K.size()==c.L.size()||int(K.size())>budget-3)return;
    Unfixed().run(move(K),f,labels);
 }
 void fallback(m labels){
    ++aMiss[room];
    if(room){
       for(int a:D)if(popcount(coord[a].support&P)>=2&&!in(c.L,a))
          each(p,coord[a].support&P)more({a,cross_at(a,p)},labels);
       for(int v:c.L)each(p,P){
          int a=cross_at(v,p);
          if(a<25||in(c.L,a)||popcount(coord[a].support&P)>=2)continue;
          int b=cross_at(a,p);if(b<25)continue;
          more({a,b},labels);
       }
    }
    each(p,labels){
       V h=coord[p].v;
       auto known=[&](V z){if(simple(z,p))attempt(z,Trace(z,&z,0));};
       if(room)for(int a:D)if(popcount(coord[a].support&P)>=2)
          known(crossV(h,coord[a].v));
       for(int i=0;i<c.k;++i){
          if(room)each(q,P){
             V y=crossV(c.v[i],coord[q].v);
             if(y!=h)known(crossV(h,y));
          }
          V z=crossV(h,c.v[i]);
          known(z);if(room)known(crossV(h,z));
          for(int j=0;j<i;++j){
             V x=crossV(c.v[i],c.v[j]);
             if(!unsupported(x))continue;
             known(crossV(h,x));
          }
       }
    }
 }
 void run(List K,int nf,m labels){
   f=nf;room=budget-3-K.size();assert(room>=0&&room<=9);++aVisits[room];
   if(!c.init(move(K),f))return;
   c.allW=false;
   if(!room){
      bool d=false;
      for(int a:c.L){
         if(popcount(coord[a].support&P)>=2)d=true;
         if(room)each(i,coord[a].support&P)if(popcount(coord[cross_at(a,i)].support&P)>=2)d=true;
      }
      if(!d)return;
   }
   m free=0,choice[24]{};
   for(int i=0;i<24;++i)if(labels&~seeds[i]){
      c.score=100000;
      if(c.cover(seeds[i]&P,0,c.blocked[i])){
          free|=bit(i);choice[i]=c.selected;
      }
   }
   int pick[25][2]{};
   m once=labels,twice=labels,used[24]{},useful=0;
   Oriented S[24];
   while(free&&twice){
      int best=-1,score=-1000000;
      each(i,free){
         int d=popcount(twice&~seeds[i]);
         if(!d)continue;
         int b=100*popcount(once&~seeds[i])+12*d+popcount(seeds[i]&P)-2*popcount(choice[i]);
         if(b>score){best=i;score=b;}
      }
      if(best<0)break;
      m v=twice&~seeds[best];used[best]=v;useful|=bit(best);free^=bit(best);
      each(i,v)pick[i][!!pick[i][0]]=best+1;
      twice&=once|~v;once&=~v;
      c.chosen=P&seeds[best];c.selected=choice[best];
      ++splits;
      auto& T=S[best];
      T.options=Symbolic(c,T.paths).get();hitSources+=T.paths.size();
   }
   each(p,labels&~once){
      auto get=[&](int i){
         Lookup E;
         V d=coord[p].v;
         for(auto& h:S[i].paths){
            if(!dot(d,h.v))continue;
            V z=crossV(d,h.v);
            if(simple(z,p)&&!h.has(z))E.entries.push_back({z,&h});
         }
         for(auto& h:self[p][i]){
            if(h.n>room)break;
            bool ok=true;
            for(int j=0;j<c.k;++j)if(h.has(c.v[j])){ok=false;break;}
            if(ok)E.entries.push_back({h.v,&h});
         }
         E.finish();return E;
      };
      Lookup A=get(pick[p][0]-1);
      if(!pick[p][1]){
         for(auto& h:A.entries){++aContacts[room];attempt(h.y,*h.t);}
      }else{
         Lookup B=get(pick[p][1]-1);
         if(A.size()>B.size())swap(A,B);
         for(auto& h:A.entries){
            ++aContacts[room];
            for(int j=B.head(h.y);j>=0;j=B.entries[j].next){
               auto& b=B.entries[j];
               if(b.y==h.y&&popcount(b.t->mask|h.t->mask)<=room)attempt(h.y,*h.t,b.t);
            }
         }
      }
   }
   if(once)fallback(once);
   each(i,useful)for(auto& add:S[i].options)more(add,used[i]);
 }
};
set<List> base;
vector<int> stable;
bool representative(const List& L){
   for(int f:stable){
      List A;
      for(int a:L){
          ready(a);A.push_back(coord[a].image[f]);
      }
      sort(A.begin(),A.end());
      if(A<L)return false;
   }
   return true;
}


void trial(const List& L,int z,int mate=-1){
 List K=L;
 int j=find(K.begin(),K.end(),z)-K.begin();
 if(j==(int)K.size())K.push_back(z);
 if(mate>=0&&!in(K,mate))K.push_back(mate);
 if((int)K.size()<=budget-2){
   ++roots[budget-2-K.size()];Fixed().run(move(K),L.size(),j);
 }
}
void anchors(const List& L){
 ++starts;
 {
   for(int v:L){
      trial(L,v);
      each(p,coord[v].support&P){
          int z=cross_at(v,p);
          if(!in(L,z))trial(L,z);
      }
   }
   for(int z:D)if(popcount(coord[z].support&P)>=2&&!in(L,z)){
      trial(L,z);
      each(p,coord[z].support&P){
         int y=cross_at(z,p);
         if(popcount(coord[y].support&P)==1&&!in(L,y))trial(L,y,z);
      }
   }
 }

 if(L.empty()){
    set<List> extra;
    for(int a:D)if(popcount(coord[a].support&P)>=2)each(p,P)if(dot(coord[a].v,coord[p].v)){
       int z=cross_at(a,p);
       if(z>=25&&extra.insert(List{z,a}).second){++newRoots;trial(L,z,a);}
    }
    set<List> seeds;
    for(int z:D)if(popcount(coord[z].support&P)>=2)each(p,coord[z].support&P){
       List H={z,cross_at(z,p)};clean(H);
       if(seeds.insert(H).second&&representative(H)){
          ++aRoots[budget-5];
          Unfixed().run(H,0,P);
       }
    }
 }else if((int)L.size()<=budget-3){
    ++aRoots[budget-3-L.size()];
    Unfixed().run(L,L.size(),P);
 }
}
void branches(List L,int j){
 if(base.insert(L).second&&representative(L))anchors(L);
 for(int i=j;i<(int)F.size();i++){
    List a=L;
    for(int v:F[i])if(!in(a,v))a.push_back(v);
    if(a.size()==L.size()||(int)a.size()>budget-2)continue;
    sort(a.begin(),a.end());branches(move(a),i+1);
 }
}
void compute(){
 base.clear();stable.clear();
 for(int f=1;f<24;++f){
    m r=0;each(i,P)r|=bit(perm25[f][i]);
    if(r==P)stable.push_back(f);
 }
 branches({},0);
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);setup();
 int c=argc>1?atoi(argv[1]):4;
 int index=argc>2?atoi(argv[2]):-1;
 assert(4<=c&&c<=8);
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;
    if(index>=0&&j!=index)continue;
    P=Y|(C0<<13);budget=18-c;
    F.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    clock_t tt=clock();
    SelfPaths().generate();compute();
    cout<<c<<" "<<j<<" "<<C0<<" "<<starts<<" "<<total(roots)<<" "<<callsB<<" "<<total(extensionsFan)<<" "<<total(visits)<<" "<<complete<<" "<<total(freeStages)<<" "<<total(growFan)<<" "<<total(aRoots)<<" "<<total(aVisits)<<" "<<total(aContacts)<<" "<<total(aReady)<<" "<<total(aMiss)<<" "<<newRoots<<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<=14;++i)if(fanCalls[i])cerr<<"fan "<<i<<" "<<fanCalls[i]<<" "<<extensionsFan[i]<<" "<<growFan[i]<<endl;
 for(int i=0;i<10;++i)if(aVisits[i])cerr<<"unfixed "<<i<<" "<<aRoots[i]<<" "<<aVisits[i]<<" "<<aContacts[i]<<" "<<aReady[i]<<" "<<aMiss[i]<<endl;
 for(int i=0;i<13;++i)if(stages[i])cerr<<i<<" "<<roots[i]<<" "<<stages[i]<<" "<<fullStages[i]<<" "<<freeStages[i]<<" "<<retryStages[i]<<" "<<moreCalls[i]<<" "<<tries[i]<<" "<<optionsBy[i]<<endl;
}
