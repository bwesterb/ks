// two POOL K SEED SECS : least subset of a pool of rays in which K pairwise non-orthogonal rays have colour 1 in every colouring (K = 1, 2, 3).
// A set does this if it has no colouring with w_i = 0, for each i.  Random shrinking, then: put rays back, shrink again.  POOL: integer coordinates up to N ("i2"), or a file.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 M; typedef array<double,3> V; int n; vector<V> R; vector<M> A; struct T{M m;}; vector<M> B;
static inline int ctz(M x){ uint64_t l=x; return l?__builtin_ctzll(l):64+__builtin_ctzll(uint64_t(x>>64)); } static inline int pc(M x){return __builtin_popcountll(x)+__builtin_popcountll(uint64_t(x>>64));}
const M ONE=1; long nodes;
V cr(const V&a,const V&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};} double dt(const V&a,const V&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V un(V a){double l=sqrt(dt(a,a)); for(auto&x:a)x/=l; return a;}
// all frames a_|_w1, b_|_w2, c_|_w3, closed form: (a.w2)(a.w3) = w2.w3 with a on the circle w1-perp
vector<array<V,3>> frames(const V&w1,const V&w2,const V&w3){ vector<array<V,3>> F; V p=un(cr(w1,un({.3,.7,.64}))),q=cr(w1,p); double p2=dt(p,w2),q2=dt(q,w2),p3=dt(p,w3),q3=dt(q,w3); double m=(p2*p3+q2*q3)/2,c=(p2*p3-q2*q3)/2,s=(p2*q3+q2*p3)/2,r=hypot(c,s); double x=(dt(w2,w3)-m)/r; if(fabs(x)>1+1e-9) return F; x=max(-1.,min(1.,x)); double ph=atan2(s,c),d=acos(x);
  for(int k=0;k<(d<1e-6?1:2);k++){ double t=(ph+(k?-d:d))/2; V a; for(int i=0;i<3;i++)a[i]=cos(t)*p[i]+sin(t)*q[i]; V b=cr(a,w2); if(dt(b,b)<1e-9) continue; b=un(b); V e=un(cr(a,b)); if(fabs(dt(e,w3))>1e-6) continue; F.push_back({a,b,e}); } return F; }
bool go(const vector<M>&b, M one, M zero){ if(++nodes>200000) return true; M best=0; int k=9; for(M t:b) if(!(t&one)){ M o=t&~zero; int c=pc(o); if(c<k){k=c;best=o; if(c==0) return false; if(c==1) break;} } if(k==9) return true;
  while(best){ int v=ctz(best); best&=best-1; if(go(b,one|ONE<<v,zero|A[v])) return true; zero|=ONE<<v; } return false; }
bool col(M S, M zero){ static vector<M> b; b.clear(); for(M t:B) if((t&S)==t) b.push_back(t); vector<M> c=b; nodes=0; return go(c,0,zero); }
int main(int c,char**a){ string P=a[1]; int K=atoi(a[2]); mt19937 g(atoi(a[3])); double L=atof(a[4]);
  if(P[0]=='i'){ int N=atoi(a[1]+1); for(int x=-N;x<=N;x++)for(int y=-N;y<=N;y++)for(int z=-N;z<=N;z++){ if(!x&&!y&&!z)continue; if(gcd(gcd(x,y),z)!=1)continue; if(x<0||(!x&&(y<0||(!y&&z<0))))continue; R.push_back({(double)x,(double)y,(double)z}); } }
  else { ifstream f(P); V v; while(f>>v[0]>>v[1]>>v[2]) R.push_back(v); }
  for(auto&v:R){ double s=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]); for(auto&x:v)x/=s; } 
  n=R.size(); auto O=[&](int i,int j){return fabs(R[i][0]*R[j][0]+R[i][1]*R[j][1]+R[i][2]*R[j][2])<1e-7;};
  // drop rays in no base, keep at most 128
  for(bool ch=true;ch;){ ch=false; n=R.size(); vector<V> Q; for(int i=0;i<n;i++){ bool k=false; for(int j=0;j<n&&!k;j++) if(O(i,j)) for(int l=0;l<j;l++) if(O(i,l)&&O(j,l)){k=true;break;} if(k)Q.push_back(R[i]); else ch=true; } R=Q; }
  n=R.size(); if(n>128){ printf("pool too large %d\n",n); return 1; } A.assign(n,0); for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(i!=j&&O(i,j)) A[i]|=ONE<<j;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int l=0;l<j;l++) if(O(i,j)&&O(i,l)&&O(j,l)) B.push_back(ONE<<i|ONE<<j|ONE<<l);
  fprintf(stderr,"pool %d rays %zu bases\n",n,B.size()); M full=n==128?~(M)0:((ONE<<n)-1); int best=999; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; long starts=0;
  auto ok=[&](M S,const vector<int>&w){ for(int x:w) if(col(S,ONE<<x)) return false; return true; };
  auto shrink=[&](M S,const vector<int>&w){ vector<int> o; for(M t=S;t;t&=t-1) o.push_back(ctz(t)); shuffle(o.begin(),o.end(),g); for(int v:o){ if(count(w.begin(),w.end(),v)) continue; M q=S&~(ONE<<v); if(ok(q,w)) S=q; } return S; };
  while(el()<L){ vector<int> w; while((int)w.size()<K){ int x=g()%n; bool f=true; for(int y:w) if(y==x||O(x,y)) f=false; if(f) w.push_back(x); } M fl=full; static int MODE=atoi(getenv("MODE")); auto F=frames(R[w[0]],R[w[1]],R[w[2]]); if(F.empty()) continue; auto fr=F[g()%F.size()];
    if(MODE) for(int i=0;i<n;i++){ bool wi=i==w[0]||i==w[1]||i==w[2]; for(int k=0;k<3;k++){ double z=fabs(dt(R[i],fr[k])); if(z>1-1e-9) fl&=~(ONE<<i); if(MODE==2&&z<1e-7&&!(wi&&i==w[k])) fl&=~(ONE<<i); } } { bool bad=false; for(int x:w) if(!(fl>>x&1)) bad=true; if(bad) continue; }
    if(!ok(fl,w)) continue; starts++;
    M S=shrink(fl,w); int s=pc(S), stall=0; { double x=0; for(int i=0;i<K;i++)for(int j=0;j<i;j++) x=max(x,acos(min(1.,fabs(dt(R[w[i]],R[w[j]]))))*180/M_PI); int k=int(x/15); static int mn[7]={99,99,99,99,99,99,99}; if(s<mn[k]){mn[k]=s; fprintf(stderr,"widest angle %d-%d: %d\n",15*k,15*k+15,s);} } while(stall<60&&el()<L){ M q=S; int k=1+g()%6; while(k--) q|=(ONE<<(g()%n))&fl; q=shrink(q,w); int z=pc(q); if(z<s) stall=0; else stall++; if(z<=s){S=q;s=z;}
      if(s<best){ best=s; int e=0,b=0; for(int i=0;i<n;i++) if(S>>i&1) e+=pc(A[i]&S); for(M t:B) b+=(t&S)==t; bool cc=col(S,0); printf("K %d: %d rays %d pairs %d bases, %s, %.0f s :",K,s,e/2,b,cc?"colourable":"UNCOLOURABLE",el()); for(int x:w) printf(" w=(%.4f,%.4f,%.4f)",R[x][0],R[x][1],R[x][2]); printf(" S:"); for(int i=0;i<n;i++) if(S>>i&1) printf(" %.6f,%.6f,%.6f",R[i][0],R[i][1],R[i][2]); printf(" F:"); for(auto&v:fr) printf(" %.6f,%.6f,%.6f",v[0],v[1],v[2]); puts(""); fflush(stdout); } } }
  fprintf(stderr,"K %d seed %s starts %ld best %d\n",K,a[3],starts,best); }
