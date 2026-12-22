// independent stage 2: verdict per structure. Lazy colourings, lazy library, no symmetry breaking, no edge prefilter, own matcher.
// usage: indep structs lib useK(0/1) ; prints per structure: SOL <n models tried> or NONE
#include <cadical.hpp>
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;
struct G{int n,m;vector<u>a;vector<int>o;};
void prep(G&p){u dn=0;for(int i=0;i<p.n;i++){int b=-1,bs=-1;for(int v=0;v<p.n;v++)if(!(dn>>v&1)){int s=100*__builtin_popcount(p.a[v]&dn)+__builtin_popcount(p.a[v]);if(s>bs){bs=s;b=v;}}p.o.push_back(b);dn|=1u<<b;}}
vector<int>im;const vector<u>*H;int hn;
bool rec(const G&p,int i,u us){if(i==p.n)return true;int v=p.o[i];u c=~us&(hn==32?~0u:(1u<<hn)-1);for(int j=0;j<i;j++)if(p.a[v]>>p.o[j]&1)c&=(*H)[im[p.o[j]]];for(;c;c&=c-1){int w=__builtin_ctz(c);if(__builtin_popcount((*H)[w])<__builtin_popcount(p.a[v]))continue;im[v]=w;if(rec(p,i+1,us|1u<<w))return true;}return false;}
int main(int c,char**v){vector<G>L;string s;ifstream l(v[2]);while(getline(l,s)){if(s.empty())continue;istringstream i(s);G g;i>>g.n>>g.m;g.a.assign(g.n,0);string t;while(i>>t){int x,y;sscanf(t.c_str(),"%d-%d",&x,&y);g.a[x]|=1u<<y;g.a[y]|=1u<<x;}prep(g);L.push_back(g);}
 const int K[18]={0,0,0,0,0,0,0,0,0,0,39,31,26,24,22,20,19,18};bool useK=atoi(v[3]);long lim=c>4?atol(v[4]):1000000000;
 ifstream f(v[1]);string tag;int n,m,idx=0;while(f>>tag>>n>>m){idx++;vector<array<int,3>>B(m);vector<u>a(n,0);vector<int>dg(n,0);for(auto&b:B){string t;f>>t;sscanf(t.c_str(),"%d,%d,%d",&b[0],&b[1],&b[2]);for(int i=0;i<3;i++){dg[b[i]]++;for(int j=0;j<3;j++)if(i!=j)a[b[i]]|=1u<<b[j];}}
  CaDiCaL::Solver S;S.set("quiet",1);auto V=[&](int x,int y){if(x>y)swap(x,y);return y*(y-1)/2+x+1;};int nv=n*(n-1)/2;
  auto cl=[&](vector<int>x){for(int q:x)S.add(q);S.add(0);};
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(a[x]>>y&1)cl({V(x,y)});
  // triangles other than the bases, and all 4-cycles, forbidden on the whole graph
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int z=y+1;z<n;z++){if((a[x]>>y&1)&&(a[x]>>z&1)&&(a[y]>>z&1))continue;cl({-V(x,y),-V(y,z),-V(x,z)});}
  for(int x=0;x<n;x++)for(int z=x+1;z<n;z++)for(int y=x+1;y<n;y++)if(y!=z)for(int w=y+1;w<n;w++)if(w!=z&&w!=x)cl({-V(x,y),-V(y,z),-V(z,w),-V(w,x)});
  for(int x=0;x<n;x++)if(dg[x]==1){vector<int>q;for(int y=0;y<n;y++)if(y!=x&&!(a[x]>>y&1))q.push_back(V(x,y));cl(q);}
  int S2=0;for(int x=0;x<n;x++)if(dg[x]>=2)S2+=dg[x];
  if(useK&&m<10){printf("%d NONE K\n",idx);continue;}
  if(useK&&m<=17&&K[m]>S2){int need=K[m]-S2;// totalizer-like unary counter over the extra-edge variables: count >= need
    vector<int>X;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(!(a[x]>>y&1))X.push_back(V(x,y));vector<int>pre(need+1,0);// pre[j]: first i contain >= j
    for(size_t i=0;i<X.size();i++){vector<int>cu(need+1,0);for(int j=1;j<=need;j++){cu[j]=++nv; // cu[j] -> pre[j] or (X and pre[j-1])
       vector<int>q={-cu[j],X[i]};if(pre[j])q.push_back(pre[j]);cl(q); if(j>1){vector<int>r={-cu[j]};if(pre[j])r.push_back(pre[j]);if(pre[j-1])r.push_back(pre[j-1]);cl(r);}}pre=cu;}
    cl({pre[need]});}
  long it=0,nc=0,nl=0;const char*res="NONE";for(;;){if(it++>lim){res="LIMIT";break;}int r=S.solve();if(r!=10)break;vector<u>g(n,0);int ne=0;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(S.val(V(x,y))>0){g[x]|=1u<<y;g[y]|=1u<<x;ne++;}
   // colouring by backtracking on bases
   u T=0;function<bool(int)>go=[&](int i){while(i<m&&((T>>B[i][0]|T>>B[i][1]|T>>B[i][2])&1))i++;if(i==m)return true;for(int q:B[i])if(!(g[q]&T)){T|=1u<<q;if(go(i+1))return true;T&=~(1u<<q);}return false;};
   if(go(0)){nc++;vector<int>q;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if((T>>x&1)&&(T>>y&1))q.push_back(V(x,y));cl(q);continue;}
   bool hit=false;H=&g;hn=n;for(auto&p:L){if(p.n>n||p.m>ne)continue;im.assign(p.n,-1);if(rec(p,0,0)){vector<int>q;for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(p.a[x]>>y&1){if(!(g[im[x]]>>im[y]&1))abort();q.push_back(-V(im[x],im[y]));}cl(q);hit=true;nl++;break;}}
   if(hit)continue;res="SOL";break;}
  printf("%d %s it=%ld col=%ld lib=%ld m=%d n=%d\n",idx,res,it,nc,nl,m,n);fflush(stdout);}
}
