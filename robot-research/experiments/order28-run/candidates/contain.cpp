// contain CORES < graphs : for every graph6 line prints "graph core" for the first core that is a (not necessarily induced) subgraph, or "graph -"
#include <cstdio>
#include <cstdint>
#include <string>
#include <vector>
#include <fstream>
#include <iostream>
#include <algorithm>
using namespace std; typedef uint64_t u; struct G{int n; vector<u> a; string s;};
G dec(const string&s){G g; g.s=s; g.n=s[0]-63; g.a.assign(g.n,0); size_t i=0; for(int v=1;v<g.n;v++)for(int w=0;w<v;w++,i++) if((s[1+i/6]-63)>>(5-i%6)&1){g.a[v]|=1ull<<w; g.a[w]|=1ull<<v;} return g;}
struct Core{G g; vector<int> ord; vector<vector<int>> back;};
static long steps; bool rec(const Core&c,const G&h,int k,int*im,u used){ if(k==c.g.n) return true; if(++steps>20000000) return false; int v=c.ord[k]; u C=~used&(h.n==64?~0ull:(1ull<<h.n)-1); for(int w:c.back[k]) C&=h.a[im[w]]; int d=__builtin_popcountll(c.g.a[v]);
 for(;C;C&=C-1){int x=__builtin_ctzll(C); if(__builtin_popcountll(h.a[x])<d) continue; im[v]=x; if(rec(c,h,k+1,im,used|1ull<<x)) return true;} return false;}
int main(int c,char**v){ vector<Core> K; ifstream f(v[1]); string s; while(f>>s){Core k; k.g=dec(s); u in=0; for(int i=0;i<k.g.n;i++){int b=-1; pair<int,int> bk{-1,-1}; for(int x=0;x<k.g.n;x++) if(!(in>>x&1)){pair<int,int> q{__builtin_popcountll(k.g.a[x]&in),__builtin_popcountll(k.g.a[x])}; if(q>bk){bk=q;b=x;}} k.ord.push_back(b); vector<int> z; for(int x=0;x<k.g.n;x++) if((k.g.a[b]&in)>>x&1) z.push_back(x); k.back.push_back(z); in|=1ull<<b;} K.push_back(k);} vector<int> o(K.size()); for(size_t i=0;i<o.size();i++) o[i]=i;
 while(cin>>s){G h=dec(s); int hit=-1; int im[64]; for(size_t i=0;i<o.size();i++){steps=0; if(rec(K[o[i]],h,0,im,0)){ const G&g=K[o[i]].g; bool ok=true; u us=0; for(int a=0;a<g.n;a++){us|=1ull<<im[a]; for(int b=0;b<a;b++) if(g.a[a]>>b&1&&!(h.a[im[a]]>>im[b]&1)) ok=false;} if(!ok||__builtin_popcountll(us)!=g.n){fprintf(stderr,"BUG\n");return 1;} hit=o[i]; rotate(o.begin(),o.begin()+i,o.begin()+i+1); break;}} printf("%s %s\n",s.c_str(),hit<0?"-":K[hit].g.s.c_str());}}
