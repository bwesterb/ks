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
struct Fixed{
 Context c;
 int f=0,room=0;
 int zi,code;
 V z;
 bool need(V y,const V* w,int u,int r){
    if(r>=2)return true;
    auto near=[&](V v,m poles){
       if(!dot(y,v))return true;
       if(r)each(p,poles)if(!dot(y,crossV(v,coord[p].v)))return true;
       return false;
    };
    for(int i=0;i<c.k;++i)if(i!=zi&&near(c.v[i],coord[c.L[i]].support&P&~c.used[i]))return true;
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
 void submit(V x,const V* w,int u){
   V y=crossV(z,x);int r=room-u;if(r<0)return;
   if(!unsupported(x)||!unsupported(y)||!need(y,w,u,r))return;
   ++tries[room];int keep=coord.size();
   List K={put(x),put(y)};if(zi>=f)K.push_back(code);
   for(int i=0;i<c.k;++i)if(i!=zi||i<f)K.push_back(c.L[i]);
   for(int i=0;i<u;++i)K.push_back(put(w[i]));
   assert((int)K.size()==budget-r);
   seen.clear();recurse(move(K),f+(zi>=f?3:2));
   trim(keep);
 }
 void use(List add){
    List K=c.L;
    for(int i:add)if(!in(K,i))K.push_back(i);
    if(K.size()==c.L.size()||(int)K.size()>budget-2)return;
    ++moreCalls[room];
    Fixed().run(move(K),f,zi);
 }
 void grow(){
    ++retryStages[room];
    for(int i=0;i<c.k;++i)if(i!=zi&&dot(z,c.v[i]))submit(crossV(z,c.v[i]),nullptr,0);
    for(int a:D)if(popcount(coord[a].support&P)>=2&&!in(c.L,a))
       each(p,coord[a].support&P)use({a,cross_at(a,p)});
    for(int v:c.L)each(p,P){
       int a=cross_at(v,p);
       if(a<25||in(c.L,a)||popcount(coord[a].support&P)>=2)continue;
       int b=cross_at(a,p);if(b<25)continue;
       use({a,b});
    }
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
   if(room>7){grow();return;}
   ++freeStages[room];
   // c.chosen is still a valid old choice with z omitted.
   vector<Trace> paths;
   Symbolic S(c,paths);S.R=room;
   auto opts=S.get();
   for(auto& add:opts)use(add);
   optionsBy[room]+=paths.size();
   if(room<=3){
      map<V,vector<const Trace*>> byX;
      for(auto& h:paths)if(dot(z,h.v)){
         V x=crossV(z,h.v);if(!unsupported(x))continue;
         V y=crossV(z,x);if(!unsupported(y))continue;
         auto t=byX.find(y);
         if(t!=byX.end())for(auto g:t->second){
             V w[6];int r=h.n;copy_n(h.add,h.n,w);
             for(int i=0;i<g->n;++i)if(!h.has(g->add[i]))w[r++]=g->add[i];
             if(r<=room)submit(x,w,r);
         }
         byX[x].push_back(&h);
      }
   }else for(auto& h:paths)if(dot(z,h.v))submit(crossV(z,h.v),h.add,h.n);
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
       for(int i=0;i<c.k;++i){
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
   if(room<=1){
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
    cout<<c<<" "<<j<<" "<<C0<<" "<<starts<<" "<<total(roots)<<" "<<callsB<<" "<<total(tries)<<" "<<total(visits)<<" "<<complete<<" "<<total(freeStages)<<" "<<total(retryStages)<<" "<<total(aRoots)<<" "<<total(aVisits)<<" "<<total(aContacts)<<" "<<total(aReady)<<" "<<total(aMiss)<<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<10;++i)if(aVisits[i])cerr<<"unfixed "<<i<<" "<<aRoots[i]<<" "<<aVisits[i]<<" "<<aContacts[i]<<" "<<aReady[i]<<" "<<aMiss[i]<<endl;
 for(int i=0;i<13;++i)if(stages[i])cerr<<i<<" "<<roots[i]<<" "<<stages[i]<<" "<<fullStages[i]<<" "<<freeStages[i]<<" "<<retryStages[i]<<" "<<moreCalls[i]<<" "<<tries[i]<<" "<<optionsBy[i]<<endl;
}
