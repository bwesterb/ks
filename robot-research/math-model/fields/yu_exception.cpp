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

int dx,dy;
m reduced;
long long endnode[15],single[15],fixedPair[15],quadratics[15];

// Once every ordinary position is known, only the exceptional
// pair remains. Its two sides each touch at least one ordinary.
void classify(){
 ++endnode[n];
 int i=dx,j=dy;
 if(popcount(adj[i])<popcount(adj[j]))swap(i,j);
 m sel=adj[i]&reduced;int u=countr_zero(sel);
 V a=placeV[u],b=placeV[countr_zero(adj[j]&reduced)];
 assert(a!=b&&dot(a,b));
 if(popcount(sel)>=2){
    V x=crossV(a,placeV[countr_zero(sel^bit(u))]);
    if(x==b)return;
    V y=crossV(x,b),z=crossV(x,y);
    each(h,reduced){
       V d=placeV[h];
       if(d==x||d==y||d==z||(!dot(x,d))!=bool(adj[i]&bit(h))
                            ||(!dot(y,d))!=bool(adj[j]&bit(h)))return;
    }
    for(V h:{x,y})if(id.contains(h)&&id.at(h)<25)return;
    ++fixedPair[n];assert(n==9);
    each(t,Z)assert(dot(z,coord[t].v));
    return;
 }
 ++single[n];assert(n==9);
 // x = u*l + v*r, y = x cross b. The condition that
 // x cross y has a support in Z gives a binary quadratic.
 V l=crossV(a,b),r=crossV(l,a);
 each(t,Z){
    V p=coord[t].v;
    if(!dot(p,a)||!dot(p,b))continue;
    ++quadratics[n];
    W A=dot(l,l)*dot(p,b),B=-dot(r,b)*dot(p,l);
    W C=dot(r,r)*dot(p,b)-dot(r,b)*dot(p,r);
    for(W h:{A,B,C})assert(-(W(1)<<60)<h&&h<(W(1)<<60));
    W D=B*B-4*A*C;if(D<0)continue;
    I v=sqrt((long double)D);
    while(W(v)*v>D)--v;
    while(W(v+1)*(v+1)<=D)++v;
    assert(W(v)*v!=D);
 }
}
// If one endpoint is in D, propagate its fixed position.
void orbit_test(m fixed){
 ++calls[n];
 if(fixed==reduced){classify();return;}
 int x=-1,best=0;
 each(i,reduced^fixed){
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
 ++minimal[n];
 for(int i=0;i<n;++i)each(j,M[i]&(bit(i)-1))if(popcount(M[i])==1&&popcount(M[j])==1){
   ++marked[n];dx=i;dy=j;reduced=full^bit(i)^bit(j);
   int pos=-1,best=0;
   each(k,reduced){
      int d=popcount(M[k])*100+popcount(adj[k]&reduced);
      if(d>best){best=d;pos=k;}
   }
   assert(best>=200);
   m reach=bit(pos);
   for(int a=0;a<n;++a)each(k,reach)reach|=adj[k]&reduced;
   assert(reach==reduced);
   for(int a:D0){
     if(popcount(coord[a].support)<popcount(M[pos]))continue;
     placeV[pos]=coord[a].v;supportV[pos]=coord[a].support;
     orbit_test(bit(pos));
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
 n=word[0]-63;if(n>9)return;assert(0<n&&n<=14);full=bit(n)-1;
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
 for(int a:D)assert(popcount(coord[a].support)<=3);
 int count=0;while(cin>>word){search();++count;}
 assert(count==25180);
 for(int j=5;j<=9;++j)
    cout<<j<<" "<<graphs_seen[j]<<" "<<minimal[j]<<" "<<marked[j]<<" "
        <<calls[j]<<" "<<endnode[j]<<" "<<fixedPair[j]<<" "
        <<single[j]<<" "<<quadratics[j]<<endl;
}
