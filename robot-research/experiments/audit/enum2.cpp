// Independent enumeration of basis structures (squarefree graphs that are unions of triangles covering all vertices).
// mode g: breadth-first, all children of everything, global deduplication by canonical graph.
// mode o: canonical deletion with a different invariant (maximal), graph encoding and orbit computation than ks.cpp.
#define WORDSIZE 64
#define MAXN 64
namespace nty{}
#include <nauty/nauty.h>
#include <bits/stdc++.h>
using namespace std;typedef uint32_t u;
int NM;unsigned long long cnt[40][40];unsigned long long calls=0;
struct S{int n=0,m=0;array<u,30>b;array<u,33>a;};
static vector<array<int,33>> gen_;static int gn;
static void au(int,int*p,int*,int,int,int){array<int,33>g;for(int i=0;i<gn;i++)g[i]=p[i];gen_.push_back(g);}
static bool ext(const S&p,u b,int k,S&c){c=p;for(int i=0;i<k;i++)c.a[c.n++]=0;c.b[c.m++]=b;for(int i=0;i<c.n;i++)if(b>>i&1)c.a[i]|=b&~(1u<<i);
 // full squarefree test, no shortcuts
 for(int i=0;i<c.n;i++)for(int j=i+1;j<c.n;j++)if(__builtin_popcount(c.a[i]&c.a[j])>1)return false;return true;}
typedef array<uint64_t,2> H;
static H canon(const S&c,int*lab,bool gens){graph g[64],cg[64];int ptn[64],orb[64];static DEFAULTOPTIONS_GRAPH(o);statsblk st;o.getcanon=TRUE;o.userautomproc=gens?au:NULL;gn=c.n;if(gens)gen_.clear();
 for(int i=0;i<c.n;i++)g[i]=0;for(int i=0;i<c.n;i++)for(int j=i+1;j<c.n;j++)if(c.a[i]>>j&1){g[i]|=bit[j];g[j]|=bit[i];}calls++;densenauty(g,lab,ptn,orb,&o,&st,1,c.n,cg);
 uint64_t h1=c.n*0x9E3779B97F4A7C15ull,h2=c.n+77;for(int i=0;i<c.n;i++){h1=(h1^(cg[i]+(h1>>29)))*0xff51afd7ed558ccdull;h1^=h1>>32;h2=(h2+cg[i])*0xc4ceb9fe1a85ec53ull;h2^=h2>>31;}return {h1,h2};}
template<class F>void children(const S&p,F f){ // all triples with at most the new vertices numbered n, n+1, n+2
 S c;int n=p.n;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(!(p.a[x]>>y&1)&&!(p.a[x]&p.a[y])){for(int z=y+1;z<n;z++)if(!(p.a[x]>>z&1)&&!(p.a[y]>>z&1)&&ext(p,1u<<x|1u<<y|1u<<z,0,c))f(c);if(n<NM&&ext(p,1u<<x|1u<<y|1u<<n,1,c))f(c);}
 if(n+2<=NM)for(int x=0;x<n;x++)if(ext(p,1u<<x|3u<<n,2,c))f(c);if(n+3<=NM&&ext(p,7u<<n,3,c))f(c);}
static u inv(const S&c,u b){int d[3],q[3],k=0;for(u t=b;t;t&=t-1){int v=__builtin_ctz(t);d[k]=__builtin_popcount(c.a[v]);u r=0;for(u s=c.a[v];s;s&=s-1)r+=__builtin_popcount(c.a[__builtin_ctz(s)]);q[k++]=r;}return d[0]*d[1]*d[2]*4096u+(q[0]+q[1]+q[2]);}
void orderly(const S&p){cnt[p.n][p.m]++;std::set<H>seen;children(p,[&](const S&c){u nb=c.b[c.m-1],iv=inv(c,nb);u I[30];for(int i=0;i<c.m;i++){I[i]=inv(c,c.b[i]);if(I[i]>iv)return;}
 int lab[64],pos[64];H h=canon(c,lab,true);for(int i=0;i<c.n;i++)pos[lab[i]]=i;
 u best=~0u,bb=0;for(int i=0;i<c.m;i++)if(I[i]==iv){u im=0;for(u t=c.b[i];t;t&=t-1)im|=1u<<pos[__builtin_ctz(t)];if(im<best){best=im;bb=c.b[i];}}
 if(bb!=nb){std::set<u>o{bb};vector<u>st{bb};bool ok=false;while(!st.empty()&&!ok){u x=st.back();st.pop_back();for(auto&g:gen_){u y=0;for(u t=x;t;t&=t-1)y|=1u<<g[__builtin_ctz(t)];if(y==nb)ok=true;if(o.insert(y).second)st.push_back(y);}}if(!ok)return;}
 if(seen.insert(h).second)orderly(c);});}
int main(int c,char**v){NM=atoi(v[2]);S e;if(v[1][0]=='o')orderly(e);
 else{vector<S>L{e};while(!L.empty()){for(auto&s:L)cnt[s.n][s.m]++;vector<S>N;std::set<H>seen;for(auto&s:L)children(s,[&](const S&c){int lab[64];if(seen.insert(canon(c,lab,false)).second)N.push_back(c);});L.swap(N);}}
 for(int n=3;n<=NM;n++){unsigned long long t=0;printf("n=%d:",n);for(int m=0;m<40;m++)if(cnt[n][m]){printf(" %d:%llu",m,cnt[n][m]);t+=cnt[n][m];}printf(" total %llu\n",t);}printf("nauty calls %llu\n",calls);}
