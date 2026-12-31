#define KS_SLOT_MARKS
#include "yu_slot_traces.hpp"

using Need=array<Pairs,25>;
Need allLabels;

struct Frame{
 Context c;
 int f=0,room=0;
 void attempt(int p,int q,V y,const Trace& t,m need,bool via=false);
 void fallback(Need labels);
 void run(List K,int nf,Need labels);
 void match(Need request,m free,const m* choice);
};
void Frame::attempt(int p,int q,V y,const Trace& t,m need,bool via){
 if(!simple(y,p))return;
 V z=crossV(coord[q].v,y);
 if(!simple(z,q))return;
 if(find(c.v,c.v+c.k,y)!=c.v+c.k||find(c.v,c.v+c.k,z)!=c.v+c.k)return;
 V U[10];int u=0;
 if(via){
    V h=crossV(coord[q].v,z);
    if(!simple(h,q))return;
    if(find(c.v,c.v+c.k,h)!=c.v+c.k)return;
    U[u++]=h;
 }
 for(int i=0;i<t.n;++i){
    if(t.add[i]==y)return;
    if(t.add[i]==z)continue;
    if(find(U,U+u,t.add[i])==U+u)U[u++]=t.add[i];
 }
 if(u>room)return;
 V x=crossV(y,z);
 each(i,P)if(!dot(x,coord[i].v))return;
 int r=room-u;
 if(!contact(c,x,U,u,r))return;
 ++work[c.k];
 int keep=coord.size();
 List K{put(x),put(y),put(z)};
 K.insert(K.end(),c.L.begin(),c.L.end());
 for(int i=0;i<u;++i)K.push_back(put(U[i]));
 seen.clear();
 recurse(move(K),f+3,need);
 while((int)coord.size()>keep){
    id.erase(coord.back().v);coord.pop_back();
 }
}
using Poly=array<I,5>;
using Curve=array<V,3>;
// When both supports are selected, the unsupported slot is
// the only possible choice. It varies on the conic g over
// homogeneous parameters [a:b] of y in p perpendicular.
struct Normal{
 int p,q;
 V A,B;
 Curve g{};
 Normal(int i,int j):p(i),q(j){
    V n=coord[p].v,s=coord[q].v;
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
    for(I d:divisors(abs(h[0])))for(I e:divisors(abs(h[n])))if(gcd(d,e)==1)
       for(I t:{d,-d})if(root(h,n,t,e))emit(point(e,t));
 }
 vector<Trace> make(m selected){
    vector<Trace> result;
    V v[4]{};
    Curve steps[4]{g};
    auto walk=[&](auto& walk,int k)->void{
       if(k>=3)return;
       int l=k+1;
       each(i,P&~selected){
          V s=coord[i].v;
          if(k&&(s==v[k]||!dot(s,v[k])))continue;
          v[l]=s;
          for(int u=0;u<3;++u)steps[l][u]=SelfPaths().project(steps[k][u],s);
          auto test=[&](V y){
             if(!simple(y,p))return;
             V z=crossV(y,coord[q].v);if(!simple(z,q))return;
             V x=crossV(y,z);each(a,P)if(!dot(x,coord[a].v))return;
             V t=x,U[6];int n=0;
             for(int h=1;h<=l;++h){
                if(t==v[h]||!dot(t,v[h]))return;
                V d=crossV(t,v[h]);t=crossV(d,v[h]);
                for(V a:{d,t})if(a==x||a==y||a==z||oldV(a))return;
                if(find(U,U+n,d)!=U+n)return;
                U[n++]=d;
                if(find(U,U+n,t)==U+n)U[n++]=t;
                else if(h<l)return;
             }
             if(n>budget-5)return;
             sort(U,U+n);result.emplace_back(y,U,n);
          };
          for(int j=0;j<k;++j)quartic(steps[j],steps[l],test);
          walk(walk,l);
       }
    };
    walk(walk,0);
    sort(result.begin(),result.end());result.erase(unique(result.begin(),result.end()),result.end());
    return result;
 }
};
map<Triple,vector<Trace>> normals;
void Frame::match(Need request,m free,const m* choice){
 // Each (p,q) has a set of possible omitted old labels n.
 // Use a colouring including n. Prefer separating the poles,
 // then omitting both, then having to select both.
 for(int pass=0;pass<3;++pass){
    m available=free;
    while(available){
       int best=-1,score=-1000000;
       each(z,available){
          m s=seeds[z]&P;
          int cnt=0;
          each(i,P)each(j,eligible[i])if(request[i][j]){
             int e=popcount(s&(bit(i)|bit(j)));
             if(e==(pass==2?2:1-pass))cnt+=popcount(request[i][j]&s);
          }
          if(!cnt)continue;
          int rate=12*cnt+popcount(s)-2*popcount(choice[z]);
          if(rate>score){best=z;score=rate;}
       }
       if(best<0)break;
       available^=bit(best);
       m s=seeds[best]&P;
       Need active{},ordered{};
       each(i,P)each(j,eligible[i])if(request[i][j]&s){
          if(popcount(s&(bit(i)|bit(j)))!=(pass==2?2:1-pass))continue;
          m need=request[i][j]&s;
          active[i][j]=need;request[i][j]^=need;
          if(pass!=2&&(s&bit(i)))ordered[j][i]=need;
          else ordered[i][j]=need;
       }
       c.chosen=s;c.selected=choice[best];
       ++splits;
       vector<Trace> paths;
       auto options=Symbolic(c,paths).get();hitSources+=paths.size();
       for(auto& add:options){
          List H=c.L;
          H.insert(H.end(),add.begin(),add.end());
          Frame().run(move(H),f,active);
       }
       each(p,P)each(q,P)if(m need=ordered[p][q]){
          if(pass==2){
             // Direct contact with x or a conflict from x alone.
             Normal y(p,q);
             for(auto& h:paths)y.contact(h.v,[&](V v){attempt(p,q,v,h,need);});
             auto [it,newKey]=normals.try_emplace(Triple{p,q,best});
             if(newKey)it->second=y.make(s);
             for(auto& h:it->second){
                if(h.n>room)break;
                bool ok=true;
                for(int i=0;i<c.k;++i)if(h.has(c.v[i])){ok=false;break;}
                if(ok)attempt(p,q,h.v,h,need);
             }
             continue;
          }
          V a=coord[p].v,b=coord[q].v;
          for(auto& h:paths){
             ++checks[c.k];
             if(dot(a,h.v))attempt(p,q,crossV(a,h.v),h,need);
             // If both supports were omitted, a present mate
             // of z is also selected. It may meet h.v.
             if(pass&&room>h.n&&dot(b,h.v)){
                V z=crossV(b,crossV(b,h.v));
                if(z!=a)attempt(p,q,crossV(a,z),h,need,true);
             }
          }
          for(auto& h:self[p][best]){
             if(h.n>room+pass)break;
             bool ok=true;
             for(int i=0;i<c.k;++i)if(h.has(c.v[i])){ok=false;break;}
             if(ok)attempt(p,q,h.v,h,need);
          }
       }
    }
 }
 each(i,P)each(j,eligible[i])if(request[i][j]){fallback(request);return;}
}
void Frame::fallback(Need labels){
 ++misses;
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
    attempt(p,q,y,h,labels[max(p,q)][min(p,q)]);
 };
 each(p,P)each(q,eligible[p])if(labels[p][q]){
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
void Frame::run(List K,int nf,Need labels){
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
    ++starts;Frame().run(L,L.size(),allLabels);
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
 allLabels={};each(i,P)each(j,eligible[i])allLabels[i][j]=P;
 base.clear();stable.clear();
 for(int f=1;f<24;++f){
    m r=0;each(i,P)r|=bit(perm25[f][i]);
    if(r==P)stable.push_back(f);
 }
 for(int d:D)if(popcount(coord[d].support&P)>=2)each(p,coord[d].support&P){
    List L={d,cross_at(d,p)};clean(L);
    if(base.insert(L).second&&representative(L)){
       ++starts;Frame().run(L,0,allLabels);
    }
 }
 branches({},0);
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);setup();
 int c=argc>1?atoi(argv[1]):4;
 int index=argc>2?atoi(argv[2]):-1;
 assert(4<=c&&c<=5);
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
    // The optional first step y to the mate of z also
    // passes through z itself. Reserve space for that step.
    normals.clear();++budget;SelfPaths().generate();--budget;compute();
    cout<<c<<" "<<j<<" "<<C0<<" "<<starts<<" "<<runs<<" "<<splits<<" "<<misses
      <<" "<<hitSources<<" "<<total(checks)<<" "<<total(work)<<" "<<total(visits)<<" "<<complete
      <<" "<<many<<" "<<growth<<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;

 }
}
