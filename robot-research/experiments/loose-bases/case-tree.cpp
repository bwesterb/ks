// tree FILE [one:i,j zero:i,j] : least number of leaves of a case tree that refutes all colourings.  FILE: "n", pairs "a b".
// Node: rays with value 1 / 0, closed under: neighbours of a 1 are 0; a base with two 0s has its third 1.  Leaf: a base of three 0s or two orthogonal 1s.
// Branch: a base without a 1, one child per free ray (2 or 3).  Exact, iterative deepening with memo.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 M; int n; vector<M> A,B; const M I=1;
static int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));} static int ctz(M x){uint64_t l=x; return l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(x>>64));}
struct H{size_t operator()(const pair<M,M>&p)const{ uint64_t h=1469598103934665603ull; for(uint64_t x:{(uint64_t)p.first,(uint64_t)(p.first>>64),(uint64_t)p.second,(uint64_t)(p.second>>64)}){h^=x;h*=1099511628211ull;h^=h>>29;} return h;}};
unordered_map<pair<M,M>,pair<int,int>,H> lo; long nodes=0; int INF=1000; double TL=50; auto T0=chrono::steady_clock::now();
bool close(M&o,M&z){ for(bool ch=true;ch;){ ch=false; for(M t=o;t;t&=t-1){ int v=ctz(t); if(A[v]&~z){z|=A[v];ch=true;} } if(o&z) return false; for(M b:B) if(!(b&o)){ M f=b&~z; if(!f) return false; if(!(f&(f-1))){o|=f;ch=true;} } } return true; }
// least leaves if <= bud, else INF
int f(M o,M z,int bud){ if(!close(o,z)) return 1; if(bud<2) return INF; auto k=make_pair(o,z); auto it=lo.find(k); if(it!=lo.end()){ if(it->second.second) return it->second.first<=bud?it->second.first:INF; if(it->second.first>bud) return INF; }
  if(!(++nodes&1023)&&chrono::duration<double>(chrono::steady_clock::now()-T0).count()>TL) throw 1;
  vector<pair<int,M>> c; for(M b:B) if(!(b&o)) c.push_back({pc(b&~z),b&~z}); if(c.empty()) { puts("COLOURABLE"); exit(0);} sort(c.begin(),c.end(),[](auto&a,auto&b){return a.first<b.first;}); set<M> seen; int best=INF;
  for(auto&[s,m]:c){ if(!seen.insert(m).second) continue; int lim=min(bud,best-1); if(s>lim) continue; int sum=0,left=s; bool ok=true; M zz=z; for(M t=m;t;t&=t-1){ M v=t&-t; left--; int r=f(o|v,z,lim-sum-left); if(r>=INF){ok=false;break;} sum+=r; } if(ok&&sum<best) best=sum; }
  lo[k]=best<INF?make_pair(best,1):make_pair(bud+1,0); return best; }
int main(int c,char**a){ ifstream g(a[1]); g>>n; A.assign(n,0); int x,y; while(g>>x>>y){A[x]|=I<<y;A[y]|=I<<x;} for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++) if(A[i]>>j&1&&A[i]>>k&1&&A[j]>>k&1) B.push_back(I<<i|I<<j|I<<k); M o=0,z=0; string lab; for(int i=2;i<c;i++){ string s=a[i]; if(s[0]=='o') o|=I<<stoi(s.substr(1)); else if(s[0]=='z') z|=I<<stoi(s.substr(1)); else TL=stod(s.substr(1)); lab+=" "+s; }
  int b=1; try{ for(;;b++){ int r=f(o,z,b); if(r<INF){ printf("%s%s: %d rays %zu bases, least leaves %d (%ld nodes)\n",a[1],lab.c_str(),n,B.size(),r,nodes); return 0; } if(b>400) break; } }catch(int){ printf("%s%s: %d rays %zu bases, more than %d leaves (time)\n",a[1],lab.c_str(),n,B.size(),b-1); } }
