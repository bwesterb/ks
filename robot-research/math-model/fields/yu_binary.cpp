#define KS_COORDINATES_ONLY
#include "yu_positions.hpp"
#include <cmath>
constexpr m available=Z;
set<m> failures,ten;
void report(m poles){
 m r=poles;
 for(const auto& g:perm25){
    m t=0;each(i,poles)t|=bit(g[i]);r=min(r,t);
 }
 for(m old:seeds)assert(poles&old);
 failures.insert(r);if(n==10)ten.insert(r);
}

V placeV[Kmax];
m supportV[Kmax];
long long graphs_seen[15],minimal[15],fully[15],calls[15],done[15];
m nedge[15];

vector<pair<int,int>> Edges;
vector<m> clauses;
string word;
// Conic test adapted from yu_pairs.cpp.
using ll=long long;
struct Pole{ll x,y,z;};
Pole pole[25];
Pole mul(Pole a,Pole b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
ll inner(Pole a,Pole b){return a.x*b.x+a.y*b.y+a.z*b.z;}
using z=__int128;
struct X{ll a,b,c;};
X turn(X x,Pole p){return {x.b*p.z-x.c*p.y,x.c*p.x-x.a*p.z,x.a*p.y-x.b*p.x};}
X turn(X x,X p){return {x.b*p.c-x.c*p.b,x.c*p.a-x.a*p.c,x.a*p.b-x.b*p.a};}
ll pd(X x,X p){return x.a*p.a+x.b*p.b+x.c*p.c;}
bool nz(X x){return x.a||x.b||x.c;}
X low(X v){
 ll a=gcd(gcd(v.a,v.b),v.c);if(!a)return v;
 return {v.a/a,v.b/a,v.c/a};
}
// s*a + t*b gives the ray, in a common projective parameter (s:t).
struct L{X a,b;};
L v[12];
L rot(L x,Pole p){return {turn(x.a,p),turn(x.b,p)};}
// Primitive coefficients on s^2, st, t^2 for orthogonality.
X sq(L u,L w){return low({pd(u.a,w.a),pd(u.a,w.b)+pd(u.b,w.a),pd(u.b,w.b)});}
int y[12],mate[12];
long long assignments,conic,rankOne,possible;
// No slot in this branch has two supports in Z, so the pairs
// are disjoint and every slot is defined by a single pole.
void test(){
 ++assignments;
 X ref{},pt{};
 // A pair of independent forms forces their common solution to
 // lie at the rational point pt on the conic a*c=b*b.
 for(int i=0;i<n;++i)each(j,adj[i]&(bit(i)-1)){
   X q=sq(v[i],v[j]);
   if(!nz(q))continue;
   if(z(q.b)*q.b<4*z(q.a)*q.c)return;
   if(nz(ref)){
     X h=low(turn(q,ref));
     if(z(h.b)*h.b!=z(h.a)*h.c)return;
     if(nz(h))pt=h;
   }else ref=q;
 }
 assert(nz(ref));++conic;
 // Recheck all graph edges and nonedges at a rational root.
 auto valid=[](ll s,ll t){
   ll b=gcd(s,t);s/=b;t/=b;
   X result[12];
   for(int i=0;i<n;i++){
     auto [h,j]=v[i];
     X x=low({h.a*s+j.a*t,h.b*s+j.b*t,h.c*s+j.c*t});result[i]=x;
     if(!nz(x))return false;
     for(int z=0;z<25;z++){
       Pole p=pole[z];
       X w{p.x,p.y,p.z};
       if(!nz(turn(x,w))||(z==y[i])!=(!pd(x,w)))return false;
     }
     for(int l=0;l<i;l++){
       if(!nz(turn(x,result[l]))||(!pd(x,result[l])!=bool(adj[i]&bit(l))))return false;
     }
   }
   return true;
 };

 if(nz(pt)){
   if(!valid(pt.a?pt.a:0,pt.a?pt.b:1))return;
 }else if(nz(ref)){
   ++rankOne;
   ll D=ref.b*ref.b-4*ref.a*ref.c;
   ll w=llround(sqrtl(D));
   assert(w>=0&&w*w<=D+w&&D<(w+1)*(w+1));
   if(w*w>D)--w;
   assert(w*w<=D&&D<(w+1)*(w+1));
   if(!ref.a){
     if(!valid(1,0)&&(!ref.b||!valid(-ref.c,ref.b)))return;
   }else if(w*w==D){
     if(!valid(w-ref.b,2*ref.a)&&!valid(-w-ref.b,2*ref.a))return;
   }else{
     // A quadratic vanishes at this irrational root iff its
     // coefficient triple is proportional to ref. Test also the
     // three components of the cross product to require distinctness.

     for(int i=0;i<n;++i){
       auto [a,b]=v[i];
       for(int u=0;u<25;u++){
         Pole p=pole[u];
         X h{p.x,p.y,p.z};
         if(!nz(turn(a,h))&&!nz(turn(b,h)))return;
         if((y[i]==u)!=(!pd(h,a)&&!pd(h,b)))return;
       }
       for(int j=0;j<i;++j){
         if(!nz(turn(sq(v[i],v[j]),ref))!=bool(adj[i]&bit(j)))return;
         X l=turn(a,v[j].a),q=turn(a,v[j].b),t=turn(b,v[j].a),r=turn(b,v[j].b);
         if(!nz(turn(X{l.a,q.a+t.a,r.a},ref))&&!nz(turn(X{l.b,q.b+t.b,r.b},ref))&&!nz(turn(X{l.c,q.c+t.c,r.c},ref)))return;
       }
     }
   }
 }
 ++possible;
 m poles=0;for(int i=0;i<n;++i)poles|=bit(y[i]);report(poles);
}
void place(m seen){
 if(seen==full){test();return;}
 int best=-1,w=-1;
 each(i,full^seen){
    int h=popcount(adj[i]&seen)*100+popcount(adj[mate[i]]&seen)*10+popcount(adj[i]);
    if(h>w){best=i;w=h;}
 }
 int i=best,j=mate[i];
 assert(!seen||(adj[i]&seen));
 each(a,available){
   Pole p=pole[a];
   bool ok=true;
   each(q,seen){
      if(((adj[i]|adj[j])&bit(q))&&(a==y[q]||!inner(p,pole[y[q]]))){ok=false;break;}
      if((adj[q]&(adj[i]|adj[j]))&&a==y[q]){ok=false;break;}
   }
   if(!ok)continue;
   if(!seen){
      Pole r=mul(p,pole[p.x?0:8]),t=mul(p,r);
      v[i]={{r.x,r.y,r.z},{t.x,t.y,t.z}};
   }else v[i]=rot(v[countr_zero(adj[i]&seen)],p);
   v[j]=rot(v[i],p);y[i]=y[j]=a;
   place(seen|bit(i)|bit(j));
 }
}

V crossV(V a,V b){
 V v;
 for(int l=0;l<3;++l){
   int u=(l+1)%3,r=(l+2)%3;
   W z=W(a[u])*b[r]-W(a[r])*b[u];
   assert(-(W(1)<<62)<z&&z<(W(1)<<62));v[l]=I(z);
 }
 return normalize(v);
}
// If one endpoint is in D, propagate its fixed position.
void orbit_test(m fixed){
 ++calls[n];
 if(fixed==full){
    ++done[n];
    m poles=0;for(int i=0;i<n;++i)each(j,M[i])poles|=supportV[i]&supportV[j];report(poles);
    return;
 }
 int x=-1,best=0;
 each(i,full^fixed){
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
void geometry(){
 int best=-1,x=-1;
 for(int i=0;i<n;++i){
    if(popcount(M[i])>3)return;
    int u=10*popcount(M[i])+popcount(adj[i]);
    if(u>best){best=u;x=i;}
 }
 ++minimal[n];
 bool disjoint=popcount(M[x])==1;
 if(disjoint)++fully[n];

 if(disjoint){
    for(int i=0;i<n;++i)mate[i]=countr_zero(M[i]);
    place(0);
 }
 for(int i=0;i<n;++i)if(disjoint||i==x){
   int d=popcount(M[i]);
   for(int a:D){
     m s=coord[a].support;
     if(popcount(s&available)<d)continue;
     placeV[i]=coord[a].v;supportV[i]=s;orbit_test(bit(i));
   }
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
   if(covered!=full)return;
   m justified=0;for(m c:clauses){m a=c&used;if(has_single_bit(a))justified|=a;}
   if(justified==used)geometry();
   return;
 }
 each(e,options){
   auto [u,v]=Edges[e];
   if((adj[u]&adj[v])||popcount(M[u])>=3||popcount(M[v])>=3)continue;
   M[u]|=bit(v);M[v]|=bit(u);
   hit(used|bit(e),banned,covered|bit(u)|bit(v));
   M[u]^=bit(v);M[v]^=bit(u);banned|=bit(e);
 }
}
void independent(m available,m used,m dominated){
 if(!available){
   if(dominated!=full)return;
   m c=bit(Edges.size())-1;each(i,used)c&=~nedge[i];
   clauses.push_back(c);return;
 }
 int i=countr_zero(available);
 independent(available^bit(i),used,dominated);
 m a=adj[i]|bit(i);
 independent(available&~a,used|bit(i),dominated|a);
}
void search(){
 n=word[0]-63;if(n>11)return;assert(0<n&&n<=14);full=bit(n)-1;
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
 ++graphs_seen[n];independent(full,0,0);
 hit(0,0,0);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 for(int i=0;i<25;++i){
    auto [a,b,c]=coord[i].v;
    pole[i]={a,b,c};
 }
 vector<string> graphs;
 while(cin>>word)graphs.push_back(word);
 assert(graphs.size()==25180);
 for(int a:D)assert(popcount(coord[a].support)<=3);
 for(m u:seeds)assert(u<bit(25));
 for(const auto& g:graphs){word=g;search();}
 for(int j=5;j<=11;++j)
    cout<<j<<" "<<graphs_seen[j]<<" "<<minimal[j]<<" "<<fully[j]<<" "<<calls[j]<<" "<<done[j]<<endl;
 cout<<"conics "<<assignments<<" "<<conic<<" "<<rankOne<<" "<<possible<<endl;
 for(m t:{50436u,51968u,54528u,205056u,208900u,418048u,631040u,2899972u})
    assert(ten.contains(t));
 cout<<"poles";
 for(m r:failures)cout<<" "<<r;
 cout<<endl;
}
