// gs: blind geometric search at fixed size n.  Rays are exact points over Z[t]/(f) reduced mod a 31-bit prime where f splits (so equalities
// are certain when they hold over the field; a false orthogonality has probability 5e-10 per test; hits are re-verified outside).
// State: n rays.  Move: replace a random ray by the cross product of two rays of the state.
// H = kappa*log2(#010-colourings of all n rays) - lambda*edges.  Metropolis, inverse temperature sawtooth 0.3..1 within a run; new random start each run.
// usage: gs n seconds seed lambda kappa steps field coordmax [cap [lb]] ; H gets +lb per edge above the cap; edges count only up to surplus = cap   field: 0=Q, d>0 = Q(sqrt d), -1.. cubic list
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32; mt19937_64 rg;
inline double rnd(){return (rg()>>11)*0x1p-53;} inline int ri(int n){return (u32)rg()%n;}
u64 P; struct V{u32 x,y,z;bool operator==(const V&o)const{return x==o.x&&y==o.y&&z==o.z;}};
u64 pw(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
u64 inv(u64 a){long long t=0,nt=1,r=P,nr=a;while(nr){long long q=r/nr;t-=q*nt;swap(t,nt);r-=q*nr;swap(r,nr);}return t<0?t+P:t;}
inline bool orth(const V&a,const V&b){return ((u64)a.x*b.x%P+(u64)a.y*b.y+(u64)a.z*b.z%P)%P==0;}
bool nrm(u64 a,u64 b,u64 c,V&r){if(a){u64 i=inv(a);r={1,(u32)(b*i%P),(u32)(c*i%P)};}else if(b){u64 i=inv(b);r={0,1,(u32)(c*i%P)};}else if(c)r={0,0,1};else return false;return true;}
inline u64 det(u64 a,u64 b,u64 c,u64 d){return (a*d%P+P-b*c%P)%P;}
bool cr(const V&a,const V&b,V&r){return nrm(det(a.y,a.z,b.y,b.z),det(a.z,a.x,b.z,b.x),det(a.x,a.y,b.x,b.y),r);}
struct Cnt{const u64*a;u64 T[400];int nt;long nodes;double s;static const long CAP=6000;u64 all;
 double ind(u64 m){if(!m)return 1;int bv=-1,bd=0;for(u64 x=m;x;x&=x-1){int v=__builtin_ctzll(x),d=__builtin_popcountll(a[v]&m);if(d>bd){bd=d;bv=v;}}
  if(!bd)return ldexp(1.0,__builtin_popcountll(m));if(bd==1){double r=1;u64 y=m;while(y){int v=__builtin_ctzll(y);if(a[v]&m){r*=3;y&=~(1ull<<v|(a[v]&m));}else{r*=2;y&=y-1;}}return r;}
  return ind(m&~(1ull<<bv))+ind(m&~(1ull<<bv)&~a[bv]);}
 void rec(u64 o,u64 z){if(++nodes>CAP)return;u64 b=0;int bc=4;for(int i=0;i<nt;i++){u64 t=T[i];if(t&o)continue;u64 av=t&~z;int c=__builtin_popcountll(av);if(!c)return;if(c<bc){bc=c;b=av;if(c==1)break;}}
  if(bc==4){s+=ind(all&~o&~z);return;}while(b){int v=__builtin_ctzll(b);b&=b-1;rec(o|1ull<<v,z|a[v]);z|=1ull<<v;}}
 // log2 count; -1 if none; 60 if capped
 double go(const u64*A,int n){a=A;nt=0;s=0;nodes=0;all=n==64?~0ull:(1ull<<n)-1;for(int i=0;i<n;i++)for(u64 x=a[i]>>i>>1;x;x&=x-1){int j=i+1+__builtin_ctzll(x);for(u64 y=(a[i]&a[j])>>j>>1;y&&nt<400;y&=y-1)T[nt++]=1ull<<i|1ull<<j|1ull<<(j+1+__builtin_ctzll(y));}
  if(!nt)return n;rec(0,0);if(nodes>CAP)return 60;return s==0?-1:log2(s);}
};
struct St{int n;V r[64];u64 a[64];int m;};
string rat(u64 v){for(long long b=1;b<20000;b++){long long a=v*b%P;if(a>(long long)P/2)a-=P;if(llabs(a)<20000)return to_string(a)+"/"+to_string(b);}return "?";}
int main(int c,char**v){int n=atoi(v[1]);double TL=atof(v[2]);int seed=atoi(v[3]);rg.seed(seed*7919+n);double la=atof(v[4]),ka=atof(v[5]);long S=atol(v[6]);int fd=atoi(v[7]),cm=atoi(v[8]);int cap=(c>9?atoi(v[9]):99)+2*n-3;double lb=c>10?atof(v[10]):0;auto gg=[&](int m){return -la*min(m,cap)+lb*max(0,m-cap);};
 // field: monic poly coefficients c0..c_{k-1}
 vector<long long>f;if(fd>0)f={-fd,0};else if(fd==-1)f={-1,-1,0};/*t^3=t+1, disc -23*/else if(fd==-2)f={-1,0,-1};/*t^3=t^2+1, -31*/else if(fd==-3)f={-1,-1,-1};/*-44*/else if(fd==-4)f={-1,-1};/*golden*/
 u64 tt=0;for(P=2147483629;;P-=2){bool pr=true;for(u64 q=3;q*q<=P&&pr;q+=2)if(P%q==0)pr=false;if(!pr)continue;if(f.empty())break;
   // root by random search with sqrt / cubic: Cantor-Zassenhaus is overkill; use p=3 mod 4 for quadratics, brute gcd for cubics
   if(fd>0){if(P%4!=3)continue;u64 s=pw(fd,(P+1)/4);if(s*s%P==(u64)fd){tt=s;break;}continue;}
   if(fd==-4){if(P%4!=3)continue;u64 s=pw(5,(P+1)/4);if(s*s%P==5){tt=(1+s)%P*inv(2)%P;break;}continue;}
   {bool ok=false;u64 st=0;/* scan: use random x^((p-1)/2) splitting on polynomials of degree<3 */
    typedef array<u64,3>Q;auto mul=[&](Q a,Q b){u64 r[5]={0,0,0,0,0};for(int i=0;i<3;i++)for(int j=0;j<3;j++)r[i+j]=(r[i+j]+a[i]*b[j])%P;for(int d=4;d>=3;d--)for(int i=0;i<3;i++)r[d-3+i]=(r[d-3+i]+r[d]*(u64)((P-f[i])%P))%P;return Q{r[0],r[1],r[2]};};
    auto pwr=[&](Q a,u64 e){Q r={1,0,0};while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;};
    if(!(pwr({0,1,0},P)==Q{0,1,0}))continue;
    for(int tr=0;tr<200&&!ok;tr++){Q g=pwr({rg()%P,1,0},(P-1)/2);g[0]=(g[0]+P-1)%P;/* gcd(g,f) linear? */
      vector<u64>A={(u64)((f[0]+(long long)P)%P),(u64)((f[1]+(long long)P)%P),(u64)((f[2]+(long long)P)%P),1},B={g[0],g[1],g[2]};auto tm=[&](vector<u64>&w){while(!w.empty()&&!w.back())w.pop_back();};tm(B);
      while(!B.empty()){while(A.size()>=B.size()){u64 q=A.back()*inv(B.back())%P;int s=A.size()-B.size();for(size_t i=0;i<B.size();i++)A[s+i]=(A[s+i]+P-q*B[i]%P)%P;tm(A);if(A.empty())break;}swap(A,B);}
      if(A.size()==2){st=(P-A[0]*inv(A[1])%P)%P;ok=true;}}
    if(ok){tt=st;break;}}
 }
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 Cnt C;long mv=0;int runs=0,hits=0;double bestc=99;map<int,int>smax;
 while(el()<TL){runs++;St s,best;double bl=99;s.n=n;
  // random start: 3 random small rays (coordinates in Z or {0,+-1,+-t,..}), grown by random cross products
  auto rc=[&]()->u64{long long a=ri(2*cm+1)-cm;if(!f.empty()&&rnd()<0.4)return (u64)(a+(long long)P)%P*tt%P;return (a+(long long)P)%P;};
  int k=0;for(int fail=0;k<n;){V w;bool ok;if(k<3)ok=nrm(rc(),rc(),rc(),w);else{int i=ri(k),j=ri(k);ok=i!=j&&cr(s.r[i],s.r[j],w);}for(int i=0;i<k&&ok;i++)if(s.r[i]==w)ok=false;if(ok){s.r[k++]=w;fail=0;}else if(++fail>2000){k=0;fail=0;}}
  s.m=0;for(int i=0;i<n;i++){s.a[i]=0;for(int j=0;j<n;j++)if(j!=i&&orth(s.r[i],s.r[j]))s.a[i]|=1ull<<j;s.m+=__builtin_popcountll(s.a[i]);}s.m/=2;
  double lc=ka?C.go(s.a,n):0;double rb=99;int mm=0;double bH=1e9;
  for(long it=0;it<S;it++){if((it&1023)==0&&el()>TL)break;mv++;double beta=0.3+0.7*fmod(it*8.0/S,1.0);
   int i=ri(n),j;if(rnd()<0.4&&s.a[i]){int q=ri(__builtin_popcountll(s.a[i]));u64 y=s.a[i];while(q--)y&=y-1;j=__builtin_ctzll(y);}else j=ri(n);if(i==j)continue;int x=ri(n);
   V w;if(!cr(s.r[i],s.r[j],w))continue;bool dup=false;u64 aw=0;for(int q=0;q<n;q++){if(s.r[q]==w){dup=true;break;}if(q!=x&&orth(s.r[q],w))aw|=1ull<<q;}if(dup)continue;
   int dm=__builtin_popcountll(aw)-__builtin_popcountll(s.a[x]);double u=-log(rnd()+1e-300)/beta;
   double de=gg(s.m+dm)-gg(s.m);if(de-ka*(max(lc,0.0)+1)>u)continue; // cannot be accepted
   u64 b[64];double nl=0;for(int q=0;q<n;q++)b[q]=s.a[q]&~(1ull<<x)|((aw>>q&1)<<x);b[x]=aw;
   if(ka)nl=C.go(b,n);else if(((mv&31)==0||dm>0)&&s.m+dm>2*n+2)nl=C.go(b,n)<0?-1:0;
   double dH=de+ka*(nl-lc);bool zero=nl<0;
   if(zero||dH<=u){s.r[x]=w;memcpy(s.a,b,n*8);s.m+=dm;lc=nl;rb=min(rb,lc);double H=ka*lc+gg(s.m);if(H<bH){bH=H;mm=s.m;best=s;bl=lc;}}
   if(zero){hits++;// vertex-critical subset
    u64 keep=(n==64?~0ull:(1ull<<n)-1);auto test=[&](u64 k){vector<int>id;for(int q=0;q<n;q++)if(k>>q&1)id.push_back(q);u64 e[64];for(size_t p=0;p<id.size();p++){e[p]=0;for(size_t q=0;q<id.size();q++)if(s.a[id[p]]>>id[q]&1)e[p]|=1ull<<q;}return C.go(e,id.size())<0;};
    for(int q=0;q<n;q++)if(test(keep&~(1ull<<q)))keep&=~(1ull<<q);int kk=__builtin_popcountll(keep),km=0;for(int q=0;q<n;q++)if(keep>>q&1)km+=__builtin_popcountll(s.a[q]&keep);
    printf("HIT t %.1f moves %ld run %d it %ld crit n %d m %d state surplus %d rays",el(),mv,runs,it,kk,km/2,s.m-2*n+3);for(int q=0;q<n;q++)if(keep>>q&1)printf(" %s,%s,%s",rat(s.r[q].x).c_str(),rat(s.r[q].y).c_str(),rat(s.r[q].z).c_str());puts("");fflush(stdout);break;}
  }
  bestc=min(bestc,rb);if(c>11){vector<int>dg;for(int q=0;q<n;q++)dg.push_back(__builtin_popcountll(best.a[q]));sort(dg.begin(),dg.end());printf("B %.2f %d deg",bl,mm-2*n+3);for(int x:dg)printf(" %d",x);printf(" :");for(int q=0;q<n;q++)printf(" %s,%s,%s",rat(best.r[q].x).c_str(),rat(best.r[q].y).c_str(),rat(best.r[q].z).c_str());puts("");}smax[mm-2*n+3]++;}
 printf("END n %d seed %d la %g ka %g S %ld field %d cm %d cap %d: moves %ld runs %d hits %d min log2 count %.2f  surplus at best H:",n,seed,la,ka,S,fd,cm,cap-2*n+3,mv,runs,hits,bestc);for(auto&[a,b]:smax)printf(" %d:%d",a,b);puts("");}
