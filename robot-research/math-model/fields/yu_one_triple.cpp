// 049zz. Independent transversals of ordinary pairs and one triple.
#define KS_COORDINATES_ONLY
#include "yu_positions.hpp"
#include <cmath>
constexpr m available=Z;
V placeV[Kmax];
m supportV[Kmax];
long long graphs_seen[15],minimal[15],marked[15],calls[15];
m nedge[15];

vector<pair<int,int>> Edges;
vector<m> clauses;
string word;
V crossV(V a,V b){
 V v;
 for(int l=0;l<3;++l){
   int u=(l+1)%3,r=(l+2)%3;
   W z=W(a[u])*b[r]-W(a[r])*b[u];
   assert(-(W(1)<<62)<z&&z<(W(1)<<62));v[l]=I(z);
 }
 return normalize(v);
}

m tri,outside;
long long disjoint[15],split[15];
long long term[15],pass[15],assume[15],open[15],poss[15],solved[15];
V raw(V,V);
// The required triple has vertices x,y,z and respective contacts
// to the already fixed ordinary rays a,b,d. Use an extra contact
// when available. Otherwise z has to solve a binary quadratic.
void classify(){
 ++term[n];
 int x=-1;each(i,tri)if(x<0||popcount(adj[i])>popcount(adj[x]))x=i;
 int y=countr_zero(tri^bit(x)),z=countr_zero(tri^bit(x)^bit(y));
 V a=placeV[countr_zero(adj[x]&outside)],b=placeV[countr_zero(adj[y]&outside)],d=placeV[countr_zero(adj[z]&outside)];
 W A=dot(a,b),B=dot(b,d),C=dot(a,d);
 if(A==0||B==0||C==0)return;
 if(popcount(adj[x])>=4){
    m near=adj[x]&outside;near&=near-1;
    V u=crossV(a,placeV[countr_zero(near)]);if(u==b)return;
    V v=crossV(u,b),w=crossV(u,v);
    for(auto [i,t]:{pair{x,u},pair{y,v},pair{z,w}}){
       each(j,outside)if(t==placeV[j]||(!dot(t,placeV[j]))!=bool(adj[i]&bit(j)))return;
       each(j,Z)if(t==coord[j].v)return;
    }
    ++pass[n];
 }else{
    ++assume[n];
    W det=dot(a,a)*dot(b,b)*dot(d,d)-A*A*dot(d,d)-B*B*dot(a,a)-C*C*dot(b,b)-2*A*B*C;
    if(det<0)return;
    ++poss[n];
    W r=sqrt((long double)det);
    while(r*r>det)--r;
    while((r+1)*(r+1)<=det)++r;
    if(r*r!=det)return;
    ++open[n];
    V g0=raw(a,d),g1=raw(d,g0);
    W T=dot(b,g0);
    assert(det==T*T-4*A*B*C);
    bool works=false;
    for(W k:{T-r,T+r}){
       V h;
       for(int l=0;l<3;++l){
          W e=k*g0[l]+2*A*g1[l];
          assert(-(W(1)<<62)<e&&e<(W(1)<<62));
          h[l]=I(e);
       }
       h=normalize(h);if(h==a||h==b)continue;
       V u=crossV(h,a),v=crossV(h,b);
       assert(!dot(u,v));
       bool good=true;
       for(auto [i,t]:{pair{x,u},pair{y,v},pair{z,h}}){
          each(j,outside)if(t==placeV[j]||(!dot(t,placeV[j]))!=bool(adj[i]&bit(j)))good=false;
          each(j,Z)if(t==coord[j].v)good=false;
       }
       if(good)works=true;
    }
    if(works)++solved[n];
 }
}
// If one endpoint is in D, propagate its fixed position.
void orbit_test(m fixed){
 ++calls[n];
 if(fixed==outside){classify();return;}
 int x=-1,best=0;
 each(i,outside^fixed){
    int d=popcount(adj[i]&fixed),e=popcount(M[i]&fixed);
    int cost=d>=2?4:e?3:d?2:0;
    int score=100*cost+10*popcount(M[i])+popcount(adj[i]);
    if(score>best){best=score;x=i;}
 }
 assert(x>=0);
 m near=adj[x]&fixed;
 int degree=popcount(M[x]);
 auto use=[&](V v){
    each(i,fixed)if(v==placeV[i]||(!dot(v,placeV[i]))!=bool(near&bit(i)))return;
    m s=0;for(int i=0;i<25;++i)if(!dot(v,coord[i].v))s|=bit(i);
    if(popcount(s&available)<degree)return;
    if(id.contains(v)&&id.at(v)<25)return;

    each(i,near&M[x]){
       m p=s&supportV[i]&available;
       if(!has_single_bit(p))return;
    }

    placeV[x]=v;supportV[x]=s;
    orbit_test(fixed|bit(x));
 };
 assert(fixed&&near);
 if(popcount(near)>=2){
    int i=countr_zero(near),j=countr_zero(near^bit(i));
    use(crossV(placeV[i],placeV[j]));return;
 }
 int i=countr_zero(near);
 m A=available;
 if(M[x]&near)A&=supportV[i];
 each(p,A)use(crossV(placeV[i],coord[p].v));
}

// A matching of ordinary pairs. Attach a pole to each pair
// and propagate one pair of linear forms by common normals.
struct Form{V a,b;};
Form var[Kmax];
int poles[Kmax];
long long vars=0,rat=0,flat=0;
V raw(V a,V b){
 V v;
 for(int l=0;l<3;++l){
   int u=(l+1)%3,r=(l+2)%3;
   W z=W(a[u])*b[r]-W(a[r])*b[u];
   assert(-(W(1)<<62)<z&&z<(W(1)<<62));v[l]=I(z);
 }
 return v;
}
Form turn(Form a,V d){return {raw(a.a,d),raw(a.b,d)};}
I narrow(W x){assert(-(W(1)<<60)<x&&x<(W(1)<<60));return I(x);}
void check(){
 ++vars;
 auto test=[](I a,I b){
    ++rat;
    auto g=gcd(a,b);a/=g;b/=g;
    each(i,outside){
       V h;
       for(int j=0;j<3;++j)h[j]=a*var[i].a[j]+b*var[i].b[j];
       placeV[i]=normalize(h);V v=placeV[i];
       if(id.contains(v)&&id.at(v)<25)return;
       each(k,outside&(bit(i)-1))if(placeV[k]==v||(!dot(placeV[k],v))!=bool(adj[i]&bit(k)))return;
    }
    classify();
 };
 each(i,outside)each(j,adj[i]&outside&(bit(i)-1)){
    Form a=var[i],b=var[j];
    I A=narrow(dot(a.a,b.a)),B=narrow(dot(a.a,b.b)+dot(a.b,b.a)),C=narrow(dot(a.b,b.b));
    if(!(A||B||C))continue;
    if(!A){
       test(1,0);if(B)test(-C,B);return;
    }
    W D=W(B)*B-4*W(A)*C;if(D<0)return;
    I t=sqrt((long double)D);while(W(t)*t>D)--t;
    while(W(t+1)*(t+1)<=D)++t;
    if(W(t)*t==D){test(-B+t,2*A);if(t)test(-B-t,2*A);}
    return;
 }
 ++flat;
}
void matching(m done){
 if(done==outside){check();return;}
 int best=-1,x=-1;each(i,outside^done){
    int d=100*popcount(adj[i]&done)+10*popcount(adj[countr_zero(M[i])]&done)+popcount(adj[i]);
    if(d>best){best=d;x=i;}
 }
 int y=countr_zero(M[x]);
 each(p,Z){
    bool ok=true;V d=coord[p].v;
    each(i,done){
       if((adj[x]|adj[y])&bit(i))if(p==poles[i]||!dot(coord[poles[i]].v,d))ok=false;
       if(p==poles[i]&&((adj[x]|adj[y])&adj[i]))ok=false;
    }
    if(!ok)continue;
    if(done){
       assert(adj[x]&done);var[x]=turn(var[countr_zero(adj[x]&done)],d);
    }else{
       V a=crossV(d,coord[p?0:8].v);
       var[x]={a,crossV(d,a)};
    }
    var[y]=turn(var[x],d);poles[x]=poles[y]=p;
    matching(done|bit(x)|bit(y));
 }
}
void geometry(){
 ++minimal[n];
 int pos=-1,best=0;
 each(k,outside){
    int d=popcount(M[k])*100+popcount(adj[k]&outside);
    if(d>best){best=d;pos=k;}
 }
 if(best<200)++disjoint[n];
 m reach=bit(pos);
 for(int a=0;a<n;++a)each(k,reach)reach|=adj[k]&outside;
 if(reach!=outside)++split[n];
 if(reach!=outside){
    bool ok=false;
    each(i,outside)if(popcount(M[i])>=2){
       int d=0;each(j,M[i])if(popcount(M[j])>=2)++d;
       if(d>=2)ok=true;
    }
    // A vertex incident to two prescribed pairs in D cannot
    // have two such neighbours along prescribed pairs.
    assert(ok);
    return;
 }
 if(best<200){matching(0);return;}
 for(int a:D0){
    if(popcount(coord[a].support)<popcount(M[pos]))continue;
    placeV[pos]=coord[a].v;supportV[pos]=coord[a].support;
    orbit_test(bit(pos));
 }
}
// A minimal unsatisfiable family is a minimal hitting set of
// the edges missed by each maximal independent set.
void hit(m used,m banned,m covered){
 m options=0;int best=100;
 for(m c:clauses)if(!(used&c)){
   m avail=c&~banned;
   if(!avail)return;
   int size=popcount(avail);
   if(size<best){best=size;options=avail;}
 }
 if(!options){
   if(covered!=outside)return;
   m justified=0;for(m c:clauses){m a=c&used;if(has_single_bit(a))justified|=a;}
   if(justified==used)geometry();
   return;
 }
 each(e,options){
   auto [u,v]=Edges[e];
   if(!((outside&bit(u))&&(outside&bit(v)))||(adj[u]&adj[v])||popcount(M[u])>=3||popcount(M[v])>=3)continue;
   M[u]|=bit(v);M[v]|=bit(u);
   hit(used|bit(e),banned,covered|bit(u)|bit(v));
   M[u]^=bit(v);M[v]^=bit(u);banned|=bit(e);
 }
}
void independent(m available,m used,m dominated){
 if(!available){
   if(dominated!=full||!(used&tri))return;
   m c=bit(Edges.size())-1;each(i,used)c&=~nedge[i];
   clauses.push_back(c);return;
 }
 int i=countr_zero(available);
 independent(available^bit(i),used,dominated);
 m a=adj[i]|bit(i);
 independent(available&~a,used|bit(i),dominated|a);
}
void search(){
 n=word[0]-63;if(n>12)return;assert(0<n&&n<=14);full=bit(n)-1;
 fill_n(adj,n,0);fill_n(M,n,0);fill_n(nedge,n,0);Edges.clear();clauses.clear();
 int b=0;
 for(int j=1;j<n;++j)for(int i=0;i<j;++i,++b){
   if(!((word[1+b/6]-63)&bit(5-b%6)))continue;

   assert(Edges.size()<31);m e=bit(Edges.size());Edges.emplace_back(i,j);
   nedge[i]|=e;nedge[j]|=e;adj[i]|=bit(j);adj[j]|=bit(i);
 }
 for(int i=0;i<n;++i)if(popcount(adj[i])<2)return;
 m reach=1;for(int j=0;j<n;++j)each(i,reach)reach|=adj[i];
 if(reach!=full)return;
 ++graphs_seen[n];
 for(int i=0;i<n;++i)each(j,adj[i]&(bit(i)-1))each(k,adj[i]&adj[j]&(bit(j)-1)){
    if(popcount(adj[i])<3||popcount(adj[j])<3||popcount(adj[k])<3)continue;
    tri=bit(i)|bit(j)|bit(k);
    outside=full^tri;
    ++marked[n];clauses.clear();independent(full,0,0);
    hit(0,0,0);
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 for(int i:D){
    assert(popcount(coord[i].support)<=3);
    int d=0;
    for(int j:D)if((coord[i].support&coord[j].support)&&!dot(coord[i].v,coord[j].v))++d;
    assert(d<=1);
 }
 int count=0;while(cin>>word){search();++count;}
 assert(count==25180+126864);
 for(int j=5;j<=12;++j){
    assert(pass[j]==0&&solved[j]==0);
    if(j<=10)assert(term[j]==0);
    if(j!=11)assert(disjoint[j]==0);
    cout<<j<<" "<<graphs_seen[j]<<" "<<marked[j]<<" "<<minimal[j]<<" "
        <<disjoint[j]<<" "<<split[j]<<" "<<calls[j]<<" "<<term[j]
        <<" "<<assume[j]<<" "<<poss[j]<<" "<<open[j]<<endl;
 }
 assert(!flat);
 cout<<"matching "<<vars<<" "<<rat<<" "<<flat<<endl;
}
