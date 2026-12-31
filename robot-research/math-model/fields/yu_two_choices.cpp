#include "yu_slot_traces.hpp"

struct Frame{
 Context c;
 int f=0,room=0;
 void attempt(int p,int q,V y,V z,const Trace& a,const Trace* b);
 void fallback(Pairs labels);
 void run(List K,int nf,Pairs labels);
 void match(const Pairs& request,m free,const m* choice);
};
void Frame::attempt(int p,int q,V y,V z,const Trace& a,const Trace* b){
 if(!b&&!simple(z,q))return;
 if(find(c.v,c.v+c.k,y)!=c.v+c.k||find(c.v,c.v+c.k,z)!=c.v+c.k)return;
 if(a.has(z)||a.has(y)||(b&&(b->has(y)||b->has(z))))return;
 V U[10];int u=a.n;
 copy_n(a.add,u,U);
 if(b)for(int i=0;i<b->n;++i)if(!a.has(b->add[i])){
    if(u==room)return;
    U[u++]=b->add[i];
 }
 int r=room-u;if(r<0)return;
 V x=crossV(y,z);
 each(i,P)if(!dot(x,coord[i].v))return;
#ifdef KS_SLOT_MARKS
 for(int i=0;i<c.k;++i)if(!dot(x,c.v[i]))return;
 for(int i=0;i<u;++i)if(!dot(x,U[i]))return;
#else
 if(!contact(c,x,U,u,r))return;
#endif
 ++work[c.k];
 int keep=coord.size();
 List K{put(x),put(y),put(z)};
 K.insert(K.end(),c.L.begin(),c.L.end());
 for(int i=0;i<u;++i)K.push_back(put(U[i]));
#ifdef KS_SLOT_MARKS
 seen.clear();recurse(move(K),f+3,P);
#else
 seen.clear();recurse(move(K),f+3);
#endif
 while((int)coord.size()>keep){
    id.erase(coord.back().v);coord.pop_back();
 }
}
// For each possible ordered pair use a selection of its
// second support omitting its first whenever possible. Join
// the two tables by the equation z = q cross y.
void Frame::match(const Pairs& request,m free,const m* choice){
 int orient[25][25]{};
 Oriented S[24];
 Pairs toDo=request;
 each(i,P)each(j,request[i])toDo[j]|=bit(i);
 m useful=0;
 while(free){
    int best=-1,score=-1000000;
    each(z,free){
       m s=seeds[z]&P;
       int cnt=0;each(i,P&~s)cnt+=popcount(toDo[i]&s);
       if(cnt==0)continue;
       int rate=12*cnt+popcount(s)-2*popcount(choice[z]);
       if(rate>score){best=z;score=rate;}
    }
    if(best<0)break;
    free^=bit(best);useful|=bit(best);
    m s=seeds[best]&P;
    each(i,P&~s){
       each(j,toDo[i]&s){
          orient[i][j]=best+1;
          S[best].labels[max(i,j)]|=bit(min(i,j));
       }
       toDo[i]&=~s;
    }
    c.chosen=s;c.selected=choice[best];
    ++splits;
    auto& T=S[best];
    T.options=Symbolic(c,T.paths).get();
    hitSources+=T.paths.size();
 }
 Pairs missing{};
 {
    Lookup table[25][24];
    auto get=[&](int p,int r)->Lookup&{
       int z=r-1;
       auto& E=table[p][z];
       if(E.done)return E;
       E.done=true;
       V d=coord[p].v;
       E.entries.reserve(S[z].paths.size());
       for(auto& t:S[z].paths){
          if(!dot(d,t.v))continue;
          V y=crossV(d,t.v);if(!simple(y,p))continue;
          E.entries.push_back({y,&t});
       }
       for(auto& t:self[p][z]){
          if(t.n>room)break;
          bool ok=true;
          for(int i=0;i<c.k;++i)if(t.has(c.v[i])){ok=false;break;}
          if(ok)E.entries.push_back({t.v,&t});
       }
       E.finish();
       return E;
    };
    each(i,P)each(j,request[i]){
       if(!orient[i][j]&&!orient[j][i]){
          missing[i]|=bit(j);continue;
       }
       int p=i,q=j;
       if(!orient[p][q])swap(p,q);
       auto a=&get(p,orient[p][q]);
       auto b=orient[q][p]?&get(q,orient[q][p]):nullptr;
       if(b&&a->size()>b->size()){swap(a,b);swap(p,q);}
       if(b&&b->empty())continue;
       for(auto& h:a->entries){
          ++checks[c.k];
          V z=crossV(coord[q].v,h.y);
          if(!b){attempt(p,q,h.y,z,*h.t,nullptr);continue;}
          for(int j=b->head(z);j>=0;j=b->entries[j].next){
             auto& w=b->entries[j];
             if(w.y==z&&popcount(w.t->mask|h.t->mask)<=room)attempt(p,q,h.y,z,*h.t,w.t);
          }
       }
    }
 }
 each(i,P)if(missing[i]){fallback(missing);break;}
 each(z,useful){
    S[z].paths.clear();S[z].paths.shrink_to_fit();
    for(auto add:S[z].options){
       List H=c.L;
       H.insert(H.end(),add.begin(),add.end());
       Frame().run(move(H),f,S[z].labels);
    }
 }
}
void Frame::fallback(Pairs labels){
 ++misses;
#ifndef KS_SLOT_MARKS
 // A colouring omitting both supports can still be used with
 // y selected. If m_z is present then it too is selected,
 // as the result of projecting y at q. That first step uses
 // the already counted z and at most one new position.
 if(c.k>=3){
    for(int best=0;best<24;++best){
       m s=P&seeds[best];
       Pairs both{};m active=0;
       each(i,P&~s){
          both[i]=labels[i]&~s;
          active|=both[i];
       }
       if(!active)continue;
       c.score=100000;
       if(!c.cover(s,0,c.blocked[best]))continue;
       ++splits;
       vector<Trace> paths;
       auto opts=Symbolic(c,paths).get();hitSources+=paths.size();
       for(auto& add:opts){
          List H=c.L;
          H.insert(H.end(),add.begin(),add.end());
          Frame().run(move(H),f,both);
       }
       each(p,P)each(q,both[p]){
          labels[p]^=bit(q);
          V a=coord[p].v,b=coord[q].v;
          auto take=[&](V y,const Trace& t,bool via=false){
             if(!simple(y,p))return;
             V z=crossV(b,y);if(!simple(z,q))return;
             V U[10];int u=0;
             if(via){
                V h=crossV(b,z);if(!simple(h,q))return;
                if(find(c.v,c.v+c.k,h)!=c.v+c.k)return;
                U[u++]=h;
             }
             for(int i=0;i<t.n;++i){
                if(t.add[i]==y)return;
                if(t.add[i]!=z&&find(U,U+u,t.add[i])==U+u)U[u++]=t.add[i];
             }
             if(u<=room)attempt(p,q,y,z,Trace(y,U,u),nullptr);
          };
          for(const auto& t:paths){
             if(dot(t.v,a))take(crossV(t.v,a),t);
             if(room>t.n&&dot(t.v,b)){
                V z=crossV(b,crossV(b,t.v));
                if(z!=a)take(crossV(a,z),t,true);
             }
          }
          for(const auto& t:self[p][best]){
             if(t.n>room+1)break;
             bool ok=true;
             for(int i=0;i<c.k;++i)if(t.has(c.v[i])){ok=false;break;}
             if(ok)take(t.v,t);
          }
       }
    }
    m need=0;each(i,P)need|=labels[i];
    if(!need)return;
 }
#endif
 // Pick the first generated position outside P and c.L.
 auto more=[&](int a,int b){
    List K=c.L;
    if(!in(K,a))K.push_back(a);
    if(!in(K,b))K.push_back(b);
    if(K.size()==c.L.size()||int(K.size())>budget-3)return;
    Frame().run(move(K),f,labels);
 };
 if(room){
    for(int a:D)if(popcount(coord[a].support&P)>=2&&!in(c.L,a))
       each(p,coord[a].support&P)more(a,cross_at(a,p));
    for(int v:c.L)each(p,P){
       int a=cross_at(v,p);
       if(a<25||in(c.L,a)||popcount(coord[a].support&P)>=2)continue;
       int b=cross_at(a,p);if(b<25)continue;
       more(a,b);
    }
 }
 auto special=[&](int p,int q,V y){
    if(!simple(y,p))return;
    Trace h{y,&y,0};
    attempt(p,q,y,crossV(coord[q].v,y),h,nullptr);
 };
 each(p,P)each(q,labels[p]){
    V a=coord[p].v,b=coord[q].v;
    for(int i=0;i<c.k;++i){
       V d=crossV(a,c.v[i]);
       special(p,q,d);if(room)special(p,q,crossV(a,d));
       d=crossV(b,c.v[i]);
       special(q,p,d);if(room)special(q,p,crossV(b,d));
       for(int j=0;j<i;++j){
          V x=crossV(c.v[i],c.v[j]);
          if(x==a||x==b)continue;
          V y=crossV(x,a),z=crossV(x,b);
          if(!dot(y,z))special(p,q,y);
       }
    }
 }
}
void Frame::run(List K,int nf,Pairs labels){
 ++runs; f=nf;room=budget-3-K.size();assert(0<=room&&room<=9);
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
 for(int z=0;z<24;++z){
    c.score=100000;
    if(c.cover(seeds[z]&P,0,c.blocked[z])){
       free|=bit(z);choice[z]=c.selected;
    }
 }
 match(labels,free,choice);
}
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
void branches(List L,int j){
 if(!L.empty()&&base.insert(L).second&&representative(L)){
    ++starts;Frame().run(L,L.size(),eligible);
 }
 for(int i=j;i<(int)F.size();i++){
    List a=L;
    for(int v:F[i])if(!in(a,v))a.push_back(v);
    if(a.size()==L.size()||(int)a.size()>budget-3)continue;
    sort(a.begin(),a.end());branches(move(a),i+1);
 }
}
void compute(){
 eligible={};
 each(i,P)each(j,P&(bit(i)-1))if(dot(coord[i].v,coord[j].v))eligible[i]|=bit(j);
 base.clear();stable.clear();
 for(int f=1;f<24;++f){
    m r=0;each(i,P)r|=bit(perm25[f][i]);
    if(r==P)stable.push_back(f);
 }
 for(int d:D)if(popcount(coord[d].support&P)>=2)each(p,coord[d].support&P){
    List L={d,cross_at(d,p)};clean(L);
    if(base.insert(L).second&&representative(L)){
       ++starts;Frame().run(L,0,eligible);
    }
 }
 branches({},0);
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);setup();
 int c=argc>1?atoi(argv[1]):4;
 int index=argc>2?atoi(argv[2]):-1;
#ifdef KS_SLOT_MARKS
 assert(4<=c&&c<=5);
#else
 assert(4<=c&&c<=8);
#endif
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;
    if(index>=0&&j!=index)continue;
#ifdef KS_SLOT_MARKS
    P=Y|(C0<<13);budget=15-c;
#else
    P=Y|(C0<<13);budget=18-c;
#endif
    F.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    clock_t tt=clock();
    SelfPaths().generate();compute();
    #ifdef KS_SLOT_MARKS
    assert(!many);
    #endif
    cout<<c<<" "<<j<<" "<<C0<<" "<<starts<<" "<<runs<<" "<<splits<<" "<<misses
      <<" "<<hitSources<<" "<<total(checks)<<" "<<total(work)<<" "<<total(visits)<<" "<<complete
      #ifdef KS_SLOT_MARKS
      <<" "<<growth
      #endif
      <<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
}
