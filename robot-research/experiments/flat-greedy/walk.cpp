// repair.  Colour orange what lies within 45 degrees of an arrow, then repair each base without orange by a chain:
// make one of its rays orange, its orange neighbours white; allowed if at most one other base loses its orange ray, which is repaired next.
// rep masters.txt K seconds seed sizes...   : Metropolis over n-subsets with every ray in <= K bases, minimising the share of arrows that can be repaired
// rep file 0 : evaluates each set of the file
#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V3; mt19937_64 rg;
double WS=getenv("WS")?atof(getenv("WS")):1,WT=getenv("WT")?atof(getenv("WT")):.05;
double U(){return (rg()>>11)*0x1p-53;} int ri(int n){return rg()%n;}
struct M{string nm;vector<V3> v;int n;vector<vector<int>> nb;vector<array<int,3>> T;vector<vector<int>> tv;};
double dt(const V3&a,const V3&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
vector<M> rd(const char*f){ifstream i(f);vector<M> r;M m;while(i>>m.nm>>m.n){m.v.resize(m.n);for(auto&x:m.v)i>>x[0]>>x[1]>>x[2];int n=m.n;m.nb.assign(n,{});m.T.clear();m.tv.assign(n,{});
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&fabs(dt(m.v[a],m.v[b]))<1e-7)m.nb[a].push_back(b);
 for(int a=0;a<n;a++)for(int b:m.nb[a])if(b>a)for(int c:m.nb[b])if(c>b&&fabs(dt(m.v[a],m.v[c]))<1e-7){for(int x:{a,b,c})m.tv[x].push_back(m.T.size());m.T.push_back({a,b,c});}
 r.push_back(m);}return r;}
struct S{ // compact graph of a subset
 int n,t;vector<V3> v;vector<vector<int>> nb,tv;vector<array<int,3>> T;int maxk=0,m=0;vector<char> c,vis;long direct=0;
 S(const M&g,const vector<int>&L){n=L.size();map<int,int> id;for(int i=0;i<n;i++)id[L[i]]=i;nb.resize(n);tv.resize(n);for(int x:L)v.push_back(g.v[x]);
  for(int i=0;i<n;i++){for(int y:g.nb[L[i]])if(id.count(y))nb[i].push_back(id[y]);m+=nb[i].size();for(int k:g.tv[L[i]]){auto&q=g.T[k];if(q[0]!=L[i])continue;if(id.count(q[1])&&id.count(q[2])){array<int,3> a={id[q[0]],id[q[1]],id[q[2]]};for(int x:a)tv[x].push_back(T.size());T.push_back(a);}}}
  m/=2;t=T.size();for(auto&x:tv)maxk=max(maxk,(int)x.size());}
 bool ok(int b){auto&q=T[b];return c[q[0]]||c[q[1]]||c[q[2]];}
 bool fix(int b){vis[b]=1;for(int r:T[b]){vector<int> fl;for(int y:nb[r])if(c[y])fl.push_back(y);c[r]=1;for(int y:fl)c[y]=0;int br=-1,k=0;for(int y:fl)for(int q:tv[y])if(q!=br&&!ok(q)){br=q;k++;}
   if(k==0)return true;if(k==1&&!vis[br]&&fix(br))return true;c[r]=0;for(int y:fl)c[y]=1;}return false;}
 int run(const V3&u){c.assign(n,0);for(int i=0;i<n;i++)c[i]=fabs(dt(u,v[i]))>M_SQRT1_2;int bad=0;for(int b=0;b<t;b++)if(!ok(b)){bad=1;vis.assign(t,0);if(!fix(b))return 0;}
  for(int i=0;i<n;i++)if(c[i])for(int y:nb[i])if(c[y]){puts("BUG");exit(1);}for(int b=0;b<t;b++)if(!ok(b)){puts("BUG2");exit(1);}
  return bad?1:2;}
};
int greedy(S&s,const V3&u,int&fails){vector<pair<double,int>> o;for(int i=0;i<s.n;i++)o.push_back({-fabs(dt(u,s.v[i])),i});sort(o.begin(),o.end());s.c.assign(s.n,0);for(auto&q:o){bool b=false;for(int y:s.nb[q.second])b|=s.c[y];if(!b)s.c[q.second]=1;}
 fails=0;int stuck=0;auto c0=s.c;for(int b=0;b<s.t;b++){s.c=c0;if(!s.ok(b)){fails++;s.vis.assign(s.t,0);if(!s.fix(b))stuck++;}}return stuck;}
int mind(S&s){int d=99;for(auto&x:s.nb)d=min(d,(int)x.size());for(auto&x:s.tv)if(x.empty())d=0;return d;}
// upper bounds for the failures: mode 0: every ray has a nearer neighbour outside the base; 1: one that has no neighbour within 45 degrees of u;
// 2,3,4: one that is possibly orange after 1,2,3 rounds of (sure: no nearer neighbour possibly orange; possible: no nearer neighbour surely orange); 9: greedy itself
int gm(S&s,const V3&u,int mode){static double t[128];static char sure[128],pos[128];int n=s.n;for(int i=0;i<n;i++){t[i]=fabs(dt(u,s.v[i]));sure[i]=0;pos[i]=1;}
 int D=mode==9?60:mode>=2?mode-1:0; if(mode==1){for(int i=0;i<n;i++)for(int y:s.nb[i])if(t[y]>M_SQRT1_2)pos[i]=0;}
 for(int d=0;d<D;d++){char a[128];for(int i=0;i<n;i++){a[i]=1;for(int y:s.nb[i])if(t[y]>t[i]&&pos[y])a[i]=0;}memcpy(sure,a,n);for(int i=0;i<n;i++){pos[i]=1;for(int y:s.nb[i])if(t[y]>t[i]&&sure[y])pos[i]=0;}}
 int f=0;for(auto&q:s.T){bool all=true;for(int r:q){bool b=false;for(int y:s.nb[r])if(y!=q[0]&&y!=q[1]&&y!=q[2]&&t[y]>t[r]&&pos[y]){b=true;break;}if(!b){all=false;break;}}f+=all;}return f;}
// matching rule: among the choices of one ray per base that agree on shared rays, take the one with the largest sum of w(x) (each ray counted per base);
// returns the number of further pairs with both rays chosen, or -1 if the bases alone have no colouring
double PW=getenv("PW")?atof(getenv("PW")):1; long NOM=0;
struct MW{S&s;double w[128],up[64],best;char st[128];vector<int> bc;int ord[64];double suf[65];vector<int> cur;MW(S&s):s(s){vector<char> v(s.t,0);int k=0;for(int r=0;r<s.t;r++)if(!v[r]){vector<int> q{r};v[r]=1;for(size_t i=0;i<q.size();i++){int b=q[i];ord[k++]=b;for(int x:s.T[b])for(int c:s.tv[x])if(!v[c]){v[c]=1;q.push_back(c);}}}}
 void rec(int k,double g){if(g+suf[k]<=best)return;if(k==s.t){best=g;bc=cur;return;}int b=ord[k];auto&q=s.T[b];int one=-1,fr[3],nf=0;for(int x:q){if(st[x]==1){if(one>=0)return;one=x;}else if(!st[x])fr[nf++]=x;}
  if(one>=0){for(int i=0;i<nf;i++)st[fr[i]]=2;rec(k+1,g+w[one]);for(int i=0;i<nf;i++)st[fr[i]]=0;return;}
  sort(fr,fr+nf,[&](int a,int b){return w[a]>w[b];});for(int i=0;i<nf;i++){for(int j=0;j<nf;j++)st[fr[j]]=j==i?1:2;cur.push_back(fr[i]);rec(k+1,g+w[fr[i]]);cur.pop_back();}for(int j=0;j<nf;j++)st[fr[j]]=0;}
 int run(const V3&u){for(int i=0;i<s.n;i++){double t=dt(u,s.v[i]);w[i]=pow(t*t,PW);st[i]=0;}suf[s.t]=0;for(int k=s.t-1;k>=0;k--){auto&q=s.T[ord[k]];suf[k]=suf[k+1]+max({w[q[0]],w[q[1]],w[q[2]]});}best=-1;cur.clear();rec(0,0);if(best<0)return -1;
  vector<char> c(s.n,0);for(int x:bc)c[x]=1;int f=0;for(int x:bc)for(int y:s.nb[x])f+=c[y];return f/2;}};
int MODE=getenv("MODE")?atoi(getenv("MODE")):9; int gr(S&s,const V3&u){return gm(s,u,MODE);}
V3 arrow(){double z=2*U()-1,p=2*M_PI*U(),r=sqrt(1-z*z);return {r*cos(p),r*sin(p),z};}
void ev(const char*tag,S&s,int N){long a=0,b=0;for(int i=0;i<N;i++){int r=s.run(arrow());a+=r==2;b+=r>0;}int d3=0;for(auto&x:s.nb)d3+=x.size()<3;
 long gf=0,gs=0,g0=0;for(int i=0;i<N;i++){int f;gs+=greedy(s,arrow(),f);gf+=f;g0+=!f;}
 {int md[6]={0,1,2,3,4,9};printf("F");for(int k:md){long z=0;for(int i=0;i<N;i++)z+=gm(s,arrow(),k);printf(" %.3f",z/(double)N);}printf(" | ");}{MW m(s);double r=0;int z=0,N0=N/5;for(int i=0;i<N0;i++){int q=s.maxk<=2?m.run(arrow()):-1;r+=max(q,0);z+=q==0;}printf("MATCH %.3f ok %.3f | ",r/N0,z/(double)N0);}printf("E_greedy %.3f E_stuck %.3f P_greedy %.3f | ",gf/(double)N,gs/(double)N,g0/(double)N);printf("%s n %d bases %d pairs %d maxk %d deg<3 %d direct %.4f repaired %.4f\n",tag,s.n,s.t,s.m,s.maxk,d3,a/(double)N,b/(double)N);fflush(stdout);}
int main(int ac,char**av){auto G=rd(av[1]);int K=atoi(av[2]);
 if(!K){for(auto&g:G){vector<int> L(g.n);iota(L.begin(),L.end(),0);S s(g,L);ev(g.nm.c_str(),s,20000);}return 0;}
 double sec=atof(av[3]);rg.seed(atoi(av[4]));int A=250;vector<V3> ar(A);for(auto&x:ar)x=arrow();int nn=ac-5;
 for(int z=0;z<nn;z++){int n=atoi(av[5+z]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double B=1e9;vector<int> BL;const M*BG=0;int runs=0;
  while(el()<sec/nn){const M&g=G[U()<.35?ri(6):ri(G.size())];if(g.n<n+2)continue;runs++;double st=el(),len=sec/nn/4;vector<int> in(g.n,0),L;vector<int> p(g.n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rg);
   L.assign(p.begin(),p.begin()+n);
   auto en=[&](const vector<int>&L){S s(g,L);double e=0;for(auto&x:s.tv)e+=3*max(0,(int)x.size()-K);for(auto&x:s.tv)e+=.5*x.empty();for(auto&x:s.nb)e+=.5*max(0,3-(int)x.size());if(s.maxk>2)return make_pair(e+9,false);double o=0,r=0;for(auto&x:ar)o+=gr(s,x);{MW m(s);for(auto&x:ar){int z=m.run(x);if(z<0){r=9*A;break;}r+=z;}}o/=A;r/=A;double g=MODE==9?min(o,r):r;return make_pair(e-6*g-.3*(o+r),s.maxk<=K&&mind(s)>=3);};
   auto e=en(L);while(el()-st<len&&el()<sec/nn){double T=1.0*(1-(el()-st)/len)+.03;auto Q=L;int i=ri(n),x;
     if(U()<.7){int a=L[ri(n)];auto&tt=g.tv[a];if(tt.empty())continue;x=g.T[tt[ri(tt.size())]][ri(3)];}else x=ri(g.n);
     if(find(L.begin(),L.end(),x)!=L.end())continue;Q[i]=x;auto f=en(Q);if(f.first<e.first||U()<exp((e.first-f.first)/T)){L=Q;e=f;if(e.second&&e.first<B){B=e.first;BL=L;BG=&g;}}}}
  if(BG){S s(*BG,BL);char tag[300];snprintf(tag,300,"K %d %s",K,BG->nm.c_str());ev(tag,s,20000);if(getenv("OUT")){printf("RAYS %d",s.n);for(auto&x:s.v)printf(" %.12f %.12f %.12f",x[0],x[1],x[2]);puts("");}}}
}
