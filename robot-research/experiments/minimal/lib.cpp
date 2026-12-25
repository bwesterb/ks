// crit: random vertex-critical uncolourable subsets of a graph (<=320 vertices), and edge-critical subgraphs.
// input lines on stdin: "name n m u v u v ..."; usage: crit reps seed [e]   (e = also make edge-critical, report min/max edges over reps)
// output per input: C name n m T : list      (one line per distinct (vertex) subset);   E name n mfull memin memax nmin nmax
#include <bits/stdc++.h>
using namespace std; typedef bitset<320> B; mt19937_64 rg;
struct G{int n;vector<B>a;vector<array<int,3>>T;vector<vector<int>>vt;
 void tri(){T.clear();vt.assign(n,{});for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(a[i][j]){B c=a[i]&a[j];for(int k=j+1;k<n;k++)if(c[k]){for(int x:{i,j,k})vt[x].push_back(T.size());T.push_back({i,j,k});}}}
 bool set1(int v,vector<signed char>&s,vector<int>&q)const{if(s[v]==1)return true;if(s[v]==0)return false;s[v]=1;for(int w=a[v]._Find_first();w<320;w=a[v]._Find_next(w)){if(s[w]==1)return false;if(s[w]<0){s[w]=0;q.push_back(w);}}return true;}
 bool prop(vector<signed char>&s,vector<int>&q,const vector<char>&al)const{while(!q.empty()){int v=q.back();q.pop_back();for(int t:vt[v]){int f=-1,z=0;bool h=false,dead=false;for(int x:T[t]){if(!al[x])dead=true;if(s[x]==1)h=true;else if(s[x]==0)z++;else f=x;}
   if(dead||h)continue;if(z==3)return false;if(z==2&&!set1(f,s,q))return false;}}return true;}
 bool rec(vector<signed char>s,const vector<char>&al)const{int bt=-1,bk=-1;for(size_t i=0;i<T.size();i++){int z=0,w=0;bool h=false;for(int x:T[i]){if(!al[x]||s[x]==1){h=true;break;}if(s[x]==0)z++;else w+=vt[x].size();}if(!h&&z*1000+w>bk){bk=z*1000+w;bt=i;}}
  if(bt<0)return true;for(int x:T[bt])if(s[x]<0){auto t=s;vector<int>q;if(set1(x,t,q)&&prop(t,q,al)&&rec(t,al))return true;vector<int>r;s[x]=0;r.push_back(x);if(!prop(s,r,al))return false;}else if(s[x]==1)return rec(s,al);return false;}
 bool col(const vector<char>&al)const{vector<signed char>s(n);for(int i=0;i<n;i++)s[i]=al[i]?-1:0;return rec(s,al);}
};

static G mk(int n,int m,const int*e,const char*k){G g;g.n=n;g.a.assign(n,B());for(int i=0;i<m;i++)if(!k||k[i])g.a[e[2*i]][e[2*i+1]]=g.a[e[2*i+1]][e[2*i]]=1;g.tri();return g;}
extern "C"{
int colourable(int n,int m,const int*e,const char*al){G g=mk(n,m,e,0);vector<char>a(n,1);if(al)a.assign(al,al+n);return g.col(a);}
// random vertex-critical subset, 0 if colourable
int vcrit(int n,int m,const int*e,unsigned long seed,char*out){rg.seed(seed);G g=mk(n,m,e,0);vector<char>al(n,1);if(g.col(al))return 0;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rg);
 for(int x:o){al[x]=0;if(g.col(al))al[x]=1;}copy(al.begin(),al.end(),out);return accumulate(al.begin(),al.end(),0);}
int ecrit(int n,int m,const int*e,unsigned long seed,char*k){rg.seed(seed);vector<char>al(n,1);fill(k,k+m,1);{G g=mk(n,m,e,k);if(g.col(al))return 0;}vector<int>o(m);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rg);int c=m;
 for(int x:o){k[x]=0;G g=mk(n,m,e,k);if(g.col(al))k[x]=1;else c--;}return c;}
}