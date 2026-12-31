#define KS_SLOT_MARKS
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
 m needMask;
 void submit(V x,const V* w,int u){
   V y=crossV(z,x);int r=room-u;if(r<0)return;
   if(!unsupported(x)||!unsupported(y))return;
   ++tries[room];int keep=coord.size();
   List K={put(x),put(y)};if(zi>=f)K.push_back(code);
   for(int i=0;i<c.k;++i)if(i!=zi||i<f)K.push_back(c.L[i]);
   for(int i=0;i<u;++i)K.push_back(put(w[i]));
   assert((int)K.size()==budget-r);
   seen.clear();recurse(move(K),f+(zi>=f?3:2),needMask);
   trim(keep);
 }
 void use(List add){
    List K=c.L;
    for(int i:add)if(!in(K,i))K.push_back(i);
    if(K.size()==c.L.size()||(int)K.size()>budget-2)return;
    ++moreCalls[room];
    Fixed().run(move(K),f,zi,needMask);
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
 void choice(m old,m t){
   c.chosen=old;c.selected=t;
   if(t&bit(zi)){
      ++fullStages[room];
      if(!room)return;
      Search S(c);S.R=room;
      auto opts=S.get();
      for(auto& add:opts)use(add);
      return;
   }
   if(room>7){grow();return;}
   ++freeStages[room];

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

 void run(List K,int nf,int j,m need){
   ++callsB;
   f=nf;room=budget-2-K.size();assert(0<=room&&room<=8);
   zi=j;code=K[zi];z=coord[code].v;++stages[room];
   if(!c.init(move(K),f))return;
   c.allW=false;
   m pick[24]{},on=0,off=0;
   for(int a=0;a<24;++a)if(seeds[a]&need){
      m s=P&seeds[a];c.score=100000;
      if(!(c.blocked[a]&bit(j))&&c.cover(s,bit(j),c.blocked[a]|c.graph[j])){
         on|=bit(a);pick[a]=c.selected;
      }else if(c.cover(s,0,c.blocked[a])){
         off|=bit(a);pick[a]=c.selected;
      }
   }
   for(m free:{on,off})while(need&&free){
      int best=-1,score=-1000000;
      each(i,free)if(seeds[i]&need){
          int d=100*popcount(seeds[i]&need)+popcount(seeds[i]&P)-3*popcount(pick[i]);
          if(d>score){best=i;score=d;}
      }
      if(best<0)break;
      m s=seeds[best]&P;
      needMask=need&s;
      choice(s,pick[best]);need^=needMask;free^=bit(best);
   }
   if(need){
      needMask=need;grow();
   }
 }
};
using Poly=array<I,5>;
using Curve=array<V,3>;
// The support of z is p. A known v blocks x, so y varies on a conic.
struct Normal{
 int p;
 V A,B;
 Curve g{};
 Normal(int i,V s):p(i){
    V n=coord[p].v;
    A=crossV(n,coord[i?0:8].v);B=crossV(n,A);
    V T[2]={A,B};
    for(int u=0;u<2;++u)for(int v=0;v<2;++v)
       for(int r=0;r<3;++r)g[u+v][r]+=dot(T[u],T[v])*s[r]-dot(T[u],s)*T[v][r];
 }
 V point(I a,I b){
    V v;
    for(int i=0;i<3;++i){
       W w=W(A[i])*a+W(B[i])*b;
       assert(-(W(1)<<62)<w&&w<(W(1)<<62));
       v[i]=I(w);
    }
    return normalize(v);
 }
 static I smallInteger(W x){assert(-(W(1)<<61)<x&&x<(W(1)<<61));return I(x);}
 template<class Emit> void contact(V v,Emit emit){
    I a=smallInteger(dot(v,g[0])),b=smallInteger(dot(v,g[1])),d=smallInteger(dot(v,g[2]));
    if(!a){
       assert(b||d);emit(point(1,0));if(b)emit(point(-d,b));return;
    }
    W D=W(b)*b-4*W(a)*d;if(D<0)return;
    I t=sqrt((long double)D);
    while(W(t)*t>D)--t;
    while(W(t+1)*(t+1)<=D)++t;
    if(W(t)*t!=D)return;
    emit(point(-b+t,2*a));if(t)emit(point(-b-t,2*a));
 }
 static const vector<I>& divisors(I a){
    static map<I,vector<I>> values;
    assert(a>0);auto& L=values[a];if(!L.empty())return L;
    for(I i=1;i<=a/i;++i)if(a%i==0){
       L.push_back(i);if(i!=a/i)L.push_back(a/i);
    }
    return L;
 }
 // Test a rational root by dividing by den*t-num. Reverse
 // first if necessary so that the quotient stays small.
 static bool root(Poly h,int n,I num,I den){
    if(abs(num)>abs(den)){swap(num,den);reverse(h.begin(),h.begin()+n+1);}
    W r=0;
    for(int i=n;i>=1;--i){
       W x=h[i]+r*num;
       if(x%den)return false;
       r=x/den;
    }
    return h[0]+r*num==0;
 }
 template<class Emit> void quartic(const Curve& r,const Curve& w,Emit emit){
    Poly h{};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)h[i+j]+=smallInteger(dot(r[i],w[j]));
    I c=0;for(auto u:h)c=gcd(c,u);assert(c>0);
    for(auto& u:h)u/=c;
    int n=4;
    if(!h[4])emit(point(0,1));
    if(!h[0])emit(point(1,0));
    while(!h[n])--n;
    while(!h[0]){
       for(int i=0;i<n;++i)h[i]=h[i+1];
       --n;
    }
    if(!n)return;
    for(I p:{5,7,11,13,17,19,23,29}){
       if(h[n]%p==0)continue;
       bool any=false;
       for(I t=0;t<p&&!any;++t){
          I v=0;
          for(int i=n;i>=0;--i)v=(t*v+h[i])%p;
          if(!v)any=true;
       }
       if(!any)return;
    }
    for(I d:divisors(abs(h[0])))for(I e:divisors(abs(h[n])))if(gcd(d,e)==1)
       for(I t:{d,-d})if(root(h,n,t,e))emit(point(e,t));
 }
};
// The remaining case. z has just one support p, and if
// z's mate is present, it too has only that support.
// Neither occurs in the rest of the pure bases.
ll aRoots[20]{},aVisits[20]{},aContacts[20]{},aMiss[20]{},aReady[20]{};
ll opp[20]{},both[20]{},solo[20]{};
struct Unfixed{
 Context c;
 int f=0,room=0;
 m needMask;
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
   Fixed().run(move(K),f,j,needMask);
   trim(keep);
 }
 void more(List add,const Pairs& labels){
    List K=c.L;
    for(int i:add)if(!in(K,i))K.push_back(i);
    if(K.size()==c.L.size()||int(K.size())>budget-3)return;
    Unfixed().run(move(K),f,labels);
 }
 void fallback(const Pairs& labels){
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
    each(p,P)if(labels[p]){
       needMask=labels[p];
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
 void direct(int p,V z,const Trace& t,const V* w,int n){
    if(n+t.n>room||!simple(z,p)||z==t.v||t.has(z)||find(w,w+n,z)!=w+n)return;
    if(find(c.v,c.v+c.k,z)!=c.v+c.k||!dot(z,t.v))return;
    V x=crossV(z,t.v),y=crossV(z,x);
    if(!unsupported(x)||!unsupported(y))return;
    ++aReady[room];int keep=coord.size();
    List K{put(x),put(y),put(z)};
    K.insert(K.end(),c.L.begin(),c.L.end());
    for(int i=0;i<t.n;++i)K.push_back(put(t.add[i]));
    for(int i=0;i<n;++i)if(!in(K,put(w[i])))K.push_back(put(w[i]));
    seen.clear();recurse(move(K),f+3,needMask);
    trim(keep);
 }
 void alone(int p,const Trace& h,Normal& u){
    int r=room-h.n;if(r<4)return;
    V d[4]{};Curve steps[4]{u.g};
    auto walk=[&](auto& walk,int k)->void{
       if(k==3||(k==2&&r<5))return;
       int l=k+1;
       each(i,P&~c.chosen){
          V pole=coord[i].v;
          if(k&&(pole==d[k]||!dot(pole,d[k])))continue;
          d[l]=pole;
          auto emit=[&](V z){
             if(!simple(z,p)||z==h.v||!dot(z,h.v))return;
             V x=crossV(z,h.v),t=crossV(z,x);
             if(!unsupported(x)||!unsupported(t))return;
             V U[6];int n=0;
             for(int j=1;j<=l;++j){
                if(t==d[j]||!dot(t,d[j]))return;
                V a=crossV(t,d[j]);t=crossV(d[j],a);
                for(V b:{a,t}){
                   if(oldV(b)||h.has(b)||find(c.v,c.v+c.k,b)!=c.v+c.k)return;
                }
                if(find(U,U+n,a)!=U+n)return;
                U[n++]=a;
                if(find(U,U+n,t)==U+n)U[n++]=t;
                else if(j<l)return;
             }
             if(n<=r)direct(p,z,h,U,n);
          };
          if(l==3&&r==5){
             if(pole!=d[1]){
                V a=crossV(pole,d[1]);
                if(!oldV(a))u.contact(a,emit);
             }
          }else{
             for(int j=0;j<3;++j)steps[l][j]=SelfPaths().project(steps[k][j],pole);
             for(int j=0;j<k;++j)u.quartic(steps[j],steps[l],emit);
             walk(walk,l);
          }
       }
    };
    walk(walk,0);
 }
 void blocked(int p,const vector<Trace>& paths){
    ++opp[room];
    V d=coord[p].v;
    for(int j=0;j<(int)paths.size();++j){
       auto& h=paths[j];
       if(!dot(d,h.v))continue;
       Normal u(p,h.v);
       if(room>=4+h.n){++solo[room];alone(p,h,u);}
       for(int i=0;i<j;++i){
          auto& l=paths[i];
          if(popcount(l.mask|h.mask)>room||!dot(d,l.v)||!dot(h.v,l.v)||l.v==h.v)continue;
          V W[6];int n=0;
          for(int k=0;k<l.n;++k)if(!h.has(l.add[k]))W[n++]=l.add[k];
          if(h.n+n>room)continue;
          ++both[room];
          u.contact(l.v,[&](V z){direct(p,z,h,W,n);});
       }
    }
 }
 void other(Pairs& labels,m avail,const m* choice){
    while(avail){
       int best=-1,score=-1000000;
       each(i,avail){
          int d=0;each(p,P&seeds[i])d+=popcount(labels[p]&seeds[i]);
          if(!d)continue;
          int b=100*d+popcount(seeds[i]&P)-3*popcount(choice[i]);
          if(b>score){best=i;score=b;}
       }
       if(best<0)break;
       m v=seeds[best]&P;avail^=bit(best);
       c.chosen=v;c.selected=choice[best];
       ++splits;
       vector<Trace> paths;
       auto opts=Symbolic(c,paths).get();hitSources+=paths.size();
       Pairs use{};
       each(p,v)if(labels[p]&v){
           needMask=use[p]=labels[p]&v;labels[p]^=needMask;
           blocked(p,paths);
       }
       for(auto& add:opts)more(add,use);
    }
 }
 void run(List K,int nf,Pairs labels){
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
   for(int i=0;i<24;++i){
      c.score=100000;
      if(c.cover(seeds[i]&P,0,c.blocked[i])){
          free|=bit(i);choice[i]=c.selected;
      }
   }
   m allChoices=free;
   while(free){
      int best=-1,score=-1000000;
      each(i,free){
         int d=0;each(p,P&~seeds[i])d+=popcount(labels[p]&seeds[i]);
         if(!d)continue;
         int b=100*d+popcount(seeds[i]&P)-2*popcount(choice[i]);
         if(b>score){best=i;score=b;}
      }
      if(best<0)break;
      m v=seeds[best]&P;free^=bit(best);
      c.chosen=v;c.selected=choice[best];
      ++splits;
      vector<Trace> paths;
      auto opts=Symbolic(c,paths).get();hitSources+=paths.size();
      Pairs use{};
      each(p,P&~v)if(labels[p]&v){
         needMask=use[p]=labels[p]&v;labels[p]^=needMask;
         V d=coord[p].v;
         for(auto& h:paths){
            if(!dot(d,h.v))continue;
            V z=crossV(d,h.v);
            if(simple(z,p)){++aContacts[room];attempt(z,h);}
         }
         for(auto& h:self[p][best]){
            if(h.n>room)break;
            bool ok=true;
            for(int j=0;j<c.k;++j)if(h.has(c.v[j])){ok=false;break;}
            if(ok){++aContacts[room];attempt(h.v,h);}
         }
      }
      for(auto& add:opts)more(add,use);
   }
   other(labels,allChoices,choice);
   each(i,P)if(labels[i]){
      fallback(labels);return;
   }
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

int variant=-1;
void trial(const List& L,int z,int mate=-1){
 List K=L;
 int j=find(K.begin(),K.end(),z)-K.begin();
 if(j==(int)K.size())K.push_back(z);
 if(mate>=0&&!in(K,mate))K.push_back(mate);
 if((int)K.size()<=budget-2){
   ++roots[budget-2-K.size()];Fixed().run(move(K),L.size(),j,P);
 }
}
void anchors(const List& L){
 ++starts;
 if(variant!=2){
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
 if(variant==1)return;
 Pairs labels{};each(i,P)labels[i]=P;
 if(L.empty()){
    set<List> seeds;
    for(int z:D)if(popcount(coord[z].support&P)>=2)each(p,coord[z].support&P){
       List H={z,cross_at(z,p)};clean(H);
       if(seeds.insert(H).second&&representative(H)){
          ++aRoots[budget-5];
          Unfixed().run(H,0,labels);
       }
    }
 }else if((int)L.size()<=budget-3){
    ++aRoots[budget-3-L.size()];
    Unfixed().run(L,L.size(),labels);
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
 assert(4<=c&&c<=5);if(argc>3)variant=atoi(argv[3]);
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;
    if(index>=0&&j!=index)continue;
    P=Y|(C0<<13);budget=15-c;
    F.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    clock_t tt=clock();
    if(variant!=1)SelfPaths().generate();compute();
    cout<<c<<" "<<j<<" "<<C0<<" "<<starts<<" "<<total(roots)<<" "<<callsB<<" "<<total(tries)<<" "<<total(visits)<<" "<<complete<<" "<<many<<" "<<hits<<" "<<total(freeStages)<<" "<<total(retryStages)<<" "<<total(aRoots)<<" "<<total(aVisits)<<" "<<total(aContacts)<<" "<<total(aReady)<<" "<<total(aMiss)<<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<=6;++i)cerr<<"blocked "<<i<<" "<<opp[i]<<" "<<both[i]<<" "<<solo[i]<<endl;
 for(int i=0;i<10;++i)if(aVisits[i])cerr<<"unfixed "<<i<<" "<<aRoots[i]<<" "<<aVisits[i]<<" "<<aContacts[i]<<" "<<aReady[i]<<" "<<aMiss[i]<<endl;
 for(int i=0;i<13;++i)if(stages[i])cerr<<i<<" "<<roots[i]<<" "<<stages[i]<<" "<<fullStages[i]<<" "<<freeStages[i]<<" "<<retryStages[i]<<" "<<moreCalls[i]<<" "<<tries[i]<<" "<<optionsBy[i]<<endl;
}
