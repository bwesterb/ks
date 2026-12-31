
// A ray is a+b sqrt(D). Rational positions are normalized with D=5.
// A branch uses at most one other nonsquare field, from one quadratic.
struct R {
    V a,b;
    I D=5;
    bool operator==(const R&)const=default;
    auto operator<=>(const R&)const=default;
    bool zero()const{return a.zero()&&b.zero();}
};
R cross(V p,R v){return {cross(p,v.a),cross(p,v.b),v.D};}
R cross(R u,R v){
    assert(u.D==v.D||u.b.zero()||v.b.zero());
    I d=u.b.zero()?v.D:u.D;
    return {cross(u.a,v.a)+d*cross(u.b,v.b),cross(u.a,v.b)+cross(u.b,v.a),d};
}
using W=__int128;
W prod(V a,V b){return W(a[0])*b[0]+W(a[1])*b[1]+W(a[2])*b[2];}
bool perp(R x,R y) {
    if(x.D!=y.D)return !prod(x.a,y.a)&&!prod(x.a,y.b)&&!prod(x.b,y.a)&&!prod(x.b,y.b);
    return prod(x.a,y.a)+x.D*prod(x.b,y.b)==0 &&
           prod(x.a,y.b)+prod(x.b,y.a)==0;
}
bool perp(R x,V p){return !prod(x.a,p)&&!prod(x.b,p);}
W gg(W a,W b){if(a<0)a=-a;if(b<0)b=-b;while(b){W t=a%b;a=b;b=t;}return a;}
I narrow(W a){I k=a;assert(a==k);return k;}
R canonical(R x){
    int i=0;
    while(i<3&&!x.a[i]&&!x.b[i])++i;
    assert(i<3);
    if(!x.b.zero()) {
        W g=0,A[3],B[3];
        for(int j=0;j<3;j++){
           A[j]=W(x.a[i])*x.a[j]-W(x.D)*x.b[i]*x.b[j];
           B[j]=W(x.a[i])*x.b[j]-W(x.b[i])*x.a[j];
           g=gg(g,A[j]);g=gg(g,B[j]);
        }
        assert(!B[i]&&A[i]);
        if(A[i]<0)g=-g;
        for(int j=0;j<3;j++){
           x.a[j]=narrow(A[j]/g);
           x.b[j]=narrow(B[j]/g);
        }
    }else{
        I g=0;
        for(I j:x.a.x)g=gcd(g,j);
        assert(g);
        if(x.a[i]<0)g=-g;
        for(I& j:x.a.x)j/=g;
    }
    if(x.b.zero())x.D=5;
    return x;
}
// Common graph and projection code goes here.

// Release temporary ray IDs after a whole subsearch.
struct Mark {
    int k=rays.size();
    ~Mark(){
       while(int(rays.size())>k){id.erase(rays.back());rays.pop_back();}
    }
};
int P,Q;
int reps[][2]={{8,11},{8,12},{9,11},{11,12},{10,12}};
M adj[n],suitable[n],common[n];
M universal[n][q];
struct Vec{V a,b;};
Vec vs[6];
int step[6];
Set frame_pool;
bool excluded(R x){
   return binary_search(frame_pool.begin(),frame_pool.end(),index_of(x));
}
I paths[6],roots[6],kept[6],univ[6];
struct Self {
    Set U;
    M seats;
    int count,who;
    bool operator==(const Self&)const=default;
    auto operator<=>(const Self&)const=default;
};
vector<Self> own;
int who;
void prepare(){
    for(int i=0;i<n;++i){
        for(int j=0;j<n;++j)if(i!=j&&dot(p[i],p[j]))adj[i]|=bit(j);
        each(k,FULL)if(!(seeds[k]&bit(i)))suitable[i]|=bit(k);
    }
    for(auto T:F)for(int a:T){
        frame_pool.push_back(a);
        each(i,normals(rays[a]))frame_pool.push_back(index_of(cross(p[i],rays[a])));
    }
    sort(frame_pool.begin(),frame_pool.end());
    assert(frame_pool.size()==72);
}
I sqroot(I x){
    I lo=0,hi=1;
    while(hi*hi<=x)hi*=2;
    while(lo+1<hi){
        I m=(lo+hi)/2;
        if(m*m<=x)lo=m;
        else hi=m;
    }
    return lo;
}
// Instantiate a real projective root and record the positions on
// the path from y up to its first conflict.
void self_root(int j,M live,I s,I t,I z,I D){
    ++roots[j];
    int a=step[0],b=who?P:Q;
    R y=canonical({s*vs[0].a+t*vs[0].b,z*vs[0].a,D});
    if(normals(y)!=bit(a))return;
    R w=canonical(cross(p[b],y));
    if(normals(w)!=bit(b))return;
    R x=canonical(cross(y,w));
    if(normals(x)||excluded(y)||excluded(w))return;
    Set U={index_of(y),index_of(w),index_of(x)};
    R history[6];history[0]=y;
    bool done=false;
    for(int i=1;i<=j;i++){
       int u=step[i];
       R c=canonical(cross(p[u],history[i-1])),d=canonical(cross(p[u],c));
       if(normals(c)!=bit(u)||normals(d)!=bit(u))return;
       for(R r:{c,d}){
          int label=index_of(r);
          if(label!=U[1]){
             if(find(U.begin(),U.end(),label)!=U.end())return;
             U.push_back(label);
          }
       }
       history[i]=d;
       for(int a=0;a<i;a++)if(perp(history[a],d))done=true;
       if(done){j=i;break;}
    }
    assert(done);
    ++kept[j];
    sort(U.begin(),U.end());
    own.push_back({U,live,j,who});
}
// For the second search only the identities are needed, since
// all choices arising from nonzero polynomials are tested globally.
bool only_masks=false;
void self_paths(int j,M live,M used){
    ++paths[j];
    for(int i=0;i+2<=j;i++){
       if(!(adj[step[j]]&bit(step[i])))continue;
       auto [a,b]=vs[i];
       auto [u,v]=vs[j];
       I A=dot(a,u),B=dot(a,v)+dot(b,u),C=dot(b,v);
       if(!(A||B||C)){
          ++univ[j];assert(j==5&&popcount(used)==5);
          each(s,live){
             auto& cur=universal[step[0]][s];
             assert(!cur||cur==used);
             cur=used;
          }
          continue;
       }
       if(only_masks)continue;
       if(!A){
          self_root(j,live,1,0,0,5);
          if(B)self_root(j,live,-C,B,0,5);
       }else{
          I disc=B*B-4*A*C;
          if(disc<0)continue;
          I r=sqroot(disc);
          if(r*r==disc){
             self_root(j,live,-B+r,2*A,0,5);
             if(r)self_root(j,live,-B-r,2*A,0,5);
          }else{
             I d=disc,g=1;
             if(disc%5==0){
                I h=sqroot(disc/5);
                if(h*h==disc/5)d=5,g=h;
             }
             for(int sign:{1,-1})self_root(j,live,-B,2*A,g*sign,d);
          }
       }
    }
    if(j==5)return;
    each(t,adj[step[j]])if(live&suitable[t]){
       step[j+1]=t;
       auto [a,b]=vs[j];
       vs[j+1]={cross(p[t],cross(p[t],a)),cross(p[t],cross(p[t],b))};
       self_paths(j+1,live&suitable[t],used|bit(t));
    }
}
void precompute(int a,int b){
   P=a;Q=b;
   own.clear();
   for(who=0;who<2;who++){
       step[0]=who?Q:P;
       V w=p[step[0]];
       V v=cross(w,p[w[0]?0:8]);
       vs[0]={v,cross(w,v)};
       self_paths(0,suitable[step[0]],0);
   }
   sort(own.begin(),own.end());
   own.erase(unique(own.begin(),own.end()),own.end());
}

long long found=0,steps_done=0;
long long tally[19]{};
// The unsupported position and all outside bases are now known.
void finish(const Set& K,int nf){
   ++steps_done;
   int k=K.size(),rem=18-k;
   assert(rem>=0&&rem<=14);
   Graph h(K);
   int t=0;
   for(M a:h.triples)if(!(a&POLES))++t;
   if(t>nf)return;
   assert(t==nf);
   ++tally[k];
   M covered=0;
   for(M s:seeds){
       if(!(s&~covered))continue;
       M c=0;
       auto early=[&](M b){c=b;return true;};
       if(!h.extend(s,early))continue;
       covered|=s;
       if(rem){
           Mark saved;
           for(auto& u:Paths(h,K,c,rem).options()){
               assert(!u.empty());
               finish(join(K,u),nf);
           }
       }
       if(rem<=13||covered==POLES)return;
   }
   ++found;
   cout<<"UNSAT "<<P<<" "<<Q<<" "<<nf<<" "<<k<<endl;
   assert(false);
}

long long launched[19],tried[19];
// Project from a known or optional source. We may reach a conflict
// among these sources, or reach y or the possible mate of z.
struct Stems: Paths {
    int a,b,nf,cap;
    Stems(const Graph& graph,const Set& K,M selected,int u,int v,int limit,int Fcnt)
      :Paths(graph,K,selected,15-int(K.size())),a(u),b(v),nf(Fcnt),cap(limit){}
    void terminal(int j,bool mate){
        int need=2*j+extra(start)+int(mate);
        if(need>space)return;
        int t=mate?b:a;
        auto v=history[j];
        if(perp(v,p[t]))return;
        ++tried[K.size()+need+3];
        R u=cross(p[t],v);
        if(u.zero()||normals(u)!=bit(t))return;
        R z=cross(p[b],u);
        if(z.zero()||normals(z)!=bit(b))return;
        R y=mate?cross(p[a],z):u;
        if(y.zero()||normals(y)!=bit(a))return;
        R x=cross(y,z);
        if(normals(x))return;
        Mark saved;
        if(excluded(y)||excluded(z))return;
        Set U={index_of(x),index_of(y),index_of(z)};
        if(mate)U.push_back(index_of(u));
        if(extra(start))U.push_back(selected[start]);
        for(int i=0;i<2*j;++i)U.push_back(index_of(positions[i]));
        sort(U.begin(),U.end());
        if(adjacent_find(U.begin(),U.end())!=U.end())return;
        auto T=join(K,U);
        if(T.size()!=K.size()+U.size())return;
        ++launched[T.size()];
        finish(T,nf+1);
    }
    void test(int j){
        R v=history[j];
        if(j){
            for(int i=0;i<j;++i)if(perp(history[i],v)){put(-1,j);return;}
        }
        for(int b0=0;b0<m;++b0)if(b0!=start&&perp(root[b0],v)){
            put(b0,j);
            if(!extra(b0))return;
        }
        terminal(j,false);
        if(j<cap&&(active&bit(b)))terminal(j,true);
        if(j>=cap||2*j+2+extra(start)>space)return;
        each(t,active){
            if(perp(v,p[t]))continue;
            R x=cross(p[t],v);
            if(x.zero())continue;
            R y=cross(p[t],x);
            if(normals(x)!=bit(t)||normals(y)!=bit(t))continue;
            positions[2*j]=x;positions[2*j+1]=y;
            history[j+1]=y;
            test(j+1);
        }
    }
    Options check(){
        for(start=0;start<m;++start)if(extra(start)<=space){
            history[0]=root[start];
            test(0);
        }
        sort(rows.begin(),rows.end());
        rows.erase(unique(rows.begin(),rows.end()),rows.end());
        return move(rows);
    }
};

struct Query {int seat,side,limit;};
// depth[12*side+i] is the number of active steps for choice i
// and that orientation. Six means ineligible for this scenario.
struct Scenario {array<int8_t,24> depth;};
using List=vector<Query>;
map<pair<int,int>,List> schedules;
List schedule(int k,M ok){
    if(k>=5){
       int h=(16-k)/2;
       assert(h<=5);
       for(int a:{0,1}){
          int u=a?Q:P;
          each(i,ok&suitable[u])if(h<5||!universal[u][i])return {{i,a,h}};
       }
       assert(false);
    }
    assert(k==0||k==3||k==4);
    auto key=make_pair(k,int(ok));
    if(schedules.count(key))return schedules[key];
    vector<Scenario> W;
    for(int modes=0;modes<4;++modes){
       auto fill=[&](auto&& self,int first,int left,array<int,12> h,M poles)->void{
           if(left>0){
              for(int i=first;i<n;++i){
                 auto g=h;
                 each(s,suitable[i])++g[s];
                 self(self,i,left-1,g,poles|bit(i));
              }
              return;
           }
           Scenario w;
           w.depth.fill(6);
           for(int a:{0,1}){
              int u=a?Q:P,v=a?P:Q;
              each(i,ok&suitable[u]){
                 bool mate=(modes&bit(1-a))&&!(seeds[i]&bit(v));
                 int count=h[i]+int(mate);
                 if(count>5)continue;
                 M all=poles|(mate?bit(v):0u),bad=universal[u][i];
                 if(count==5&&bad&&!(bad&~all))continue;
                 w.depth[12*a+i]=count;
              }
           }
           W.push_back(w);
       };
       fill(fill,0,(15-k-popcount(unsigned(modes)))/2,{},0);
    }
    // Greedily cover all scenarios. The floating-point score affects
    // order only. Exact tests determine which entries are covered.
    int depth[24];fill_n(depth,24,-1);
    while(!W.empty()){
       int counts[24][6]{};
       for(auto& w:W)for(int j=0;j<24;++j)if(w.depth[j]<6)++counts[j][w.depth[j]];
       double best=0;
       int at=-1,len=0;
       for(int j=0;j<24;++j){
          int cost=1,total=0;
          for(int h=0;h<=5;++h){
             total+=counts[j][h];
             if(total>cost*best){best=double(total)/cost;at=j;len=h;}
             cost*=5;
          }
       }
       assert(at>=0);
       depth[at]=len;
       erase_if(W,[&](const Scenario& w){return w.depth[at]<=len;});
    }
    List g;
    for(int i=0;i<24;++i)if(depth[i]>=0)g.push_back({i%12,i/12,depth[i]});
    return schedules[key]=g;
}

long long loose[19];
set<Set> checked;
// Here the ray positions of x,y,z and of their possible outside
// mates have not yet been included in K.
void dynamic(const Set& K,int nf){
    int k=K.size();
    assert(k<=15);
    if(k<=12&&!checked.insert(K).second)return;
    Graph h(K);
    int t=0;
    for(M a:h.triples)if(!(a&POLES))++t;
    if(t>nf)return;
    assert(t==nf);
    ++loose[k];
    M ok=0,selections[12]{};
    each(i,FULL){
       auto found=[&](M c){selections[i]=c;return true;};
       if(h.extend(seeds[i],found))ok|=bit(i);
    }
    assert(popcount(ok)>=3);
    set<Set> branches;
    for(auto g:schedule(k,ok)){
       int a=g.side?Q:P,b=g.side?P:Q;
       assert(!(seeds[g.seat]&bit(a))&&selections[g.seat]);
       auto u=Stems(h,K,selections[g.seat],a,b,g.limit,nf).check();
       branches.insert(u.begin(),u.end());
    }
    for(auto& u:branches){
        assert(!u.empty());
        auto r=join(K,u);
        assert(r.size()==K.size()+u.size());
        dynamic(r,nf);
    }
}
int serial=0;
void frames(const Set& K,int i=0){
    int j=serial++;
    {
       checked.clear();
       if(j<5||j%50==0)cerr<<"progress "<<P<<" "<<Q<<" frame "<<j<<" "<<steps_done<<" labels "<<rays.size()<<endl;
       Mark saved;
       dynamic(K,K.size()/3);
    }
    if(K.size()==15)return;
    for(int t=i;t<12;++t)frames(join(K,F[t]),t+1);
}

long long tested[19]{};
void extra_frames(const Set& K,int nf=1,int first=0){
    ++tested[K.size()];
    finish(K,nf);
    if(K.size()+3>18)return;
    for(int i=first;i<12;++i){
        auto r=join(K,F[i]);
        if(r.size()==K.size()+3)extra_frames(r,nf+1,i+1);
    }
}

int main(int argc,char** argv){
    read_data();
    prepare();
    int from=argc>1?atoi(argv[1]):0;
    int to=argc>2?atoi(argv[2]):10;
    assert(0<=from&&from<to&&to<=10);
    for(int stage=from;stage<to;++stage){
        Mark saved;
        auto [a,b]=reps[stage%5];
        bool self=stage<5;
        steps_done=found=0;
        fill_n(tested,19,0);
        fill_n(loose,19,0);
        fill_n(launched,19,0);
        fill_n(tried,19,0);
        for(auto& row:universal)fill_n(row,12,0);
        only_masks=!self;
        precompute(a,b);
        if(self){
           set<Set> checked_self;
           for(const auto& row:own)if(checked_self.insert(row.U).second)extra_frames(row.U);
           cout<<stage<<" self "<<a<<" "<<b<<" "<<checked_self.size()<<" "
               <<accumulate(tested,tested+19,0LL)<<" "<<steps_done<<endl;
        }else{
           schedules.clear();
           serial=0;
           frames({});
           assert(serial==1586);
           cout<<stage<<" known "<<a<<" "<<b<<" "<<accumulate(loose,loose+19,0LL)<<" "
               <<accumulate(launched,launched+19,0LL)<<" "<<steps_done<<endl;
        }
    }
}
