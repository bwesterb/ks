#include "yu_slot_traces.hpp"
ll stages[20]{},findT[20]{},projection[20]{},extended[20]{},branchesT[20]{},touched[20]{};
ll ordinary[20]{},reached[20]{},marked[20]{},roomfree[20]{};
bool unsupported(V x){each(p,P)if(!dot(x,coord[p].v))return false;return true;}
void trim(int keep){
 while((int)coord.size()>keep){
    id.erase(coord.back().v);coord.pop_back();
 }
}
// Three specified nonperpendicular contacts assigned to three
// different slots of a rational basis necessarily pass this test.
bool compatible(V a,V b,V v){
 if(!small(a,100000)||!small(b,100000)||!small(v,100000))return true;
 W aa=dot(a,a),bb=dot(b,b),cc=dot(v,v),ab=dot(a,b),ac=dot(a,v),bc=dot(b,v);
 W D=aa*bb*cc-aa*bc*bc-bb*ac*ac-cc*ab*ab-2*ab*bc*ac;
 if(D<0)return false;
 W t=sqrt((long double)D);while(t*t>D)--t;while((t+1)*(t+1)<=D)++t;
 return t*t==D;
}
struct TripleCase{
 Context c;
 int f=0,room=0;
#ifdef KS_SLOT_MARKS
 m need=0,A=0,available=0;
#else
 m A=0,available=0,avoid=0;
#endif
 void add(List L,m target){
    List K=c.L;
    for(int a:L)if(!in(K,a))K.push_back(a);
    if(K.size()==c.L.size()||(int)K.size()>budget-3)return;
#ifdef KS_SLOT_MARKS
    ++extended[room];TripleCase().run(move(K),f,target,need);
#else
    ++extended[room];TripleCase().run(move(K),f,target,avoid);
#endif
 }
 // Two slots are determined. Validate the known contacts and
 // finish with the appropriate ordinary projection search.
 void identify(V x,V y){
    if(!unsupported(y))return;
    V z=crossV(x,y);if(!unsupported(z))return;
    m touch=0;
    for(int j=0;j<c.k;++j){
       V b=c.v[j];if(b==x||b==y||b==z)return;
       if(!dot(x,b)||!dot(y,b)||!dot(z,b))touch|=bit(j);
    }
#ifdef KS_SLOT_MARKS
    if(A&~touch)return;
#else
    if((A&~touch)||(touch&avoid))return;
#endif
    each(i,touch)if(c.graph[i]&touch)return;
    ++findT[room];
    int keep=coord.size();
    List K{put(x),put(y),put(z)};
    K.insert(K.end(),c.L.begin(),c.L.end());
#ifdef KS_SLOT_MARKS
    seen.clear();recurse(move(K),f+3,need);
#else
    seen.clear();recurse(move(K),f+3);
#endif
    trim(keep);
 }
 // Take one generation step, including the first slot of
 // the exceptional basis when necessary.
 void generate(){
    ++branchesT[room];
    auto grow=[&](V v){
       each(p,P){
          V a=crossV(v,coord[p].v);
          if(oldV(a)||find(c.v,c.v+c.k,a)!=c.v+c.k)continue;
          int t=put(a);
          if(popcount(coord[t].support&P)>=2)continue;
          int r=cross_at(t,p);if(r<25)continue;
          add({t,r},A);
       }
    };
    if(room){
       for(int a:D)if(popcount(coord[a].support&P)>=2&&!in(c.L,a))
          each(p,coord[a].support&P)add({a,cross_at(a,p)},A);
       for(int v:c.L)grow(coord[v].v);
    }
    each(i,available)each(j,available&(bit(i)-1)&~c.graph[i]){
       if(c.graph[i]&c.graph[j])continue;
       V x=crossV(c.v[i],c.v[j]);
       if(!unsupported(x))continue;
       if(room)grow(x);
       each(t,available&~(c.graph[i]|c.graph[j]))if(dot(x,c.v[t])){
          V y=crossV(x,c.v[t]);identify(x,y);
       }
    }
 }
#ifdef KS_SLOT_MARKS
 void run(List K,int nf,m target,m candidates){
    need=candidates;
    f=nf;A=target;room=budget-3-K.size();assert(room>=0&&room<=9);++stages[room];
    if(!c.init(move(K),f))return;
    c.allW=false;
    available=c.all;
    each(i,A)available&=~c.graph[i];
    if(A&~available||popcount(available)+room<3)return;
    int targetMax=room<=3?2:room<=6?1:0;
    m chosen[24]{},ok=0;
    for(int i=0;i<24;++i){
       m s=P&seeds[i];if(!(s&need))continue;
       c.score=100000;
       if(!c.cover(s,0,c.blocked[i]|(targetMax?0:A)))continue;
       if(!room){
          if(popcount(c.selected&available)<3)need&=~s;
          if(!need)return;
          continue;
       }
       if(popcount(c.selected&A)>targetMax)continue;
       chosen[i]=c.selected;ok|=bit(i);
    }
    while(ok&&need){
       int best=-1,score=100000;
       each(i,ok){
          m s=P&seeds[i];if(!(s&need))continue;
          int opt=popcount(chosen[i]&available&~A);
          int d=(room<=3?10:4)*opt+popcount(chosen[i])-2*popcount(s)-10*popcount(need&s);
          if(d<score){score=d;best=i;}
       }
       if(best<0)break;
       m keep=need;
       need&=seeds[best];
       project(best,chosen[best]);
       need=keep&~seeds[best];
       ok&=~bit(best);
    }
    if(!need)return;
    ++roomfree[room];generate();
 }
 void project(int best,m selected){
#else
 void run(List K,int nf,m target,m denied=0){
    avoid=denied;f=nf;A=target;room=budget-3-K.size();assert(room>=0&&room<=9);++stages[room];
    if(!c.init(move(K),f))return;
    c.allW=false;
    if(!room)for(int i=0;i<c.k;++i){
       if(popcount(c.graph[i])+popcount(coord[c.L[i]].support&P)<3)A|=bit(i);
    }
    available=c.all&~avoid;
    each(i,A)available&=~c.graph[i];
    if(A&~available||popcount(available)+room<4)return;
    int targetMax=room<=3?2:room<=6?1:0;
    int best=-1,score=1000000;
    m selected=0;
    for(int i=0;i<24;++i){
       m s=P&seeds[i];
       c.score=100000;
       if(!c.cover(s,0,c.blocked[i]|A)&&(!targetMax||!c.cover(s,0,c.blocked[i])))continue;
       if(!room){
          if(popcount(c.selected&available)<3)return;
          continue;
       }
       if(popcount(c.selected&A)>targetMax)continue;
       int opt=popcount(c.selected&available&~A);
       int d=(room<=3?10:4)*opt+popcount(c.selected)+20*popcount(c.selected&A)-2*popcount(s);
       if(d<score){score=d;best=i;selected=c.selected;}
       if(room<=1&&!opt&&!(c.selected&A))break;
    }
    if(best<0){
       ++roomfree[room];generate();return;
    }
#endif
    ++projection[room];
    c.chosen=P&seeds[best];c.selected=selected;
    vector<Trace> paths;
    auto opts=Symbolic(c,paths).get();
    ordinary[room]+=opts.size();reached[room]+=paths.size();
    for(auto& L:opts)add(L,A);
    if(popcount(selected&available)+room<3)return;
    // A is a set of confirmed contacts with the unknown basis.
    // Use a cheapest trace to an additional selected contact.
    int seen=popcount(A&selected);
#ifndef KS_SLOT_MARKS
    m skip=avoid;
#endif
    for(auto& h:paths){
       if(h.n){
          int r=room-h.n;
          if(r<2-seen)continue;
#ifndef KS_SLOT_MARKS
          if(!r){
             m t=A&selected;assert(popcount(t)==2);
             if(!compatible(c.v[countr_zero(t)],c.v[countr_zero(t&(t-1))],h.v))continue;
          }
#endif
          // Every remaining position would have to be a direct
          // blocker, requiring reuse of a blocked endpoint.
          if(seen<2&&h.n>=2&&r==2-seen){
             bool reuse=false;
             for(int j=h.n%2;j<h.n;j+=2){
                if(!small(h.add[j],5))continue;
                auto a=id.find(h.add[j]);
                if(a!=id.end()&&popcount(coord[a->second].support&P)>=2)reuse=true;
             }
             if(!reuse)continue;
          }
          bool ok=true;each(i,A)if(!dot(h.v,c.v[i]))ok=false;
          if(!ok)continue;
          List B=c.L;
          for(int i=0;i<h.n;++i)B.push_back(put(h.add[i]));
          auto x=find(B.begin(),B.end(),put(h.v));assert(x!=B.end());
          m next=A|bit(x-B.begin());
#ifdef KS_SLOT_MARKS
          ++marked[room];TripleCase().run(move(B),f,next,need);
       }else{
          m k=0;
          each(i,available&~A)if(c.v[i]==h.v)k=bit(i);
          if(k){++marked[room];TripleCase().run(c.L,f,A|k,need);}
       }
#else
          ++marked[room];TripleCase().run(move(B),f,next,avoid|(available&selected&~A));
       }else{
          m k=0;
          each(i,available&~A)if(c.v[i]==h.v)k=bit(i);
          if(k){++marked[room];TripleCase().run(c.L,f,A|k,skip);skip|=k;}
       }
#endif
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

int verbose=0;
ll roots[20]{};
void anchors(const List& L){
 if(L.empty()){
    set<List> seeds;
    for(int z:D)if(popcount(coord[z].support&P)>=2)each(p,coord[z].support&P){
       List H={z,cross_at(z,p)};clean(H);
       if(seeds.insert(H).second&&representative(H)){
          ++roots[budget-5];
          if(verbose)cerr<<"root "<<starts<<" "<<total(stages)<<" "<<total(findT)<<" "<<total(branchesT)<<" "<<clock()/1e6<<endl;
          ++starts;TripleCase().run(H,0,0,marks?P:0);
       }
    }
 }else if((int)L.size()<=budget-3){
    ++roots[budget-3-L.size()];
    ++starts;TripleCase().run(L,L.size(),0,marks?P:0);
 }
}
void branches(List L,int j){
 if(base.insert(L).second&&representative(L))anchors(L);
 for(int i=j;i<(int)F.size();i++){
    List a=L;
    for(int v:F[i])if(!in(a,v))a.push_back(v);
    if(a.size()==L.size()||(int)a.size()>budget-3)continue;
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
 assert(4<=c&&c<=(marks?5:8));if(argc>3)verbose=atoi(argv[3]);
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;
    if(index>=0&&j!=index)continue;
    P=Y|(C0<<13);budget=(marks?15:18)-c;
    F.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    clock_t tt=clock();
    compute();
    cout<<c<<" "<<j<<" "<<C0<<" "<<starts<<" "<<total(stages)<<" "<<total(projection)
        <<" "<<total(marked)<<" "<<total(extended)<<" "<<total(branchesT)
        <<" "<<total(findT)<<" "<<total(visits)<<" "<<complete;
#ifdef KS_SLOT_MARKS
    cout<<" "<<many<<" "<<hits;
#endif
    cout<<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<10;++i)if(stages[i])cerr<<i<<" "<<roots[i]<<" "<<stages[i]<<" "<<projection[i]<<" "<<ordinary[i]<<" "<<marked[i]<<" "<<extended[i]<<" "<<branchesT[i]<<" "<<findT[i]<<endl;
}
