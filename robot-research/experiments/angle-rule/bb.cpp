// With the environment variable NOPAIRS the pair problems are skipped (they follow from the triples of shorter configurations).
// bb6 = bb5 + tightening: in the pass over a box every coordinate of every point, and every coefficient of G, is intersected with its own
// mean value enclosure  value(midpoint) + sum_j gradient_j(box) * [-r_j, r_j]  (and point coordinates with [-1,1]).
// bb5 = bb4 with a better rule for leaving the inner loop (the outer terms are only judged on psi-intervals of width <= 2 pi / 2^DMIN).
// bb4 = bb2 + monotonicity in t for triples.  A box (in all variables) is accepted if (a) G > 0 on it, or (b) dG/dt <= 0 on it
// (interval gradient).  In addition G > 0 is proved on the top face t = L by (a) alone.  Then G > 0 everywhere: if G <= 0 at
// (t,y,psi), let s be the largest value in [t, L] with G(s,y,psi) <= 0; s < L; a box that contains (s,y,psi) and points above it in t
// is of kind (a): contradiction, or of kind (b): then G <= 0 just above s as well: contradiction.   (notebook/27)
// bb6 J LDEG [maxboxes [only [from [upto]]]]   (only = -1: all) : certified branch and bound; as bb.cpp, but for a triple the direction psi of the LAST derived point
// (always a member of the triple) is treated in an inner loop: with f = A + B cos psi + C sin psi the unnormalised last point,
//   G(psi) = 4 (p.p')(p.f)(p'.f) - (n.f)^2 = W(p,p',c) |f|^2,  n = p x p',  |f|^2 >= 4 tau > 0,
// so W > 0 iff G > 0; the nine coefficients p.A, .. , n.C and p.p' are computed once per outer box (value at the midpoint and
// interval gradient), and G is bounded on psi-intervals by the mean value form in all variables.
// CLAIM proved when the program prints "ALL PROVED": for every Thales configuration with at most J derived points
// on two unit vectors v, q at angle t in [0, LDEG], every triple of distinct points p, p', g has
//     W(p,p',g) = 4 (p.p')(p.g)(p'.g) - det[p,p',g]^2 > 0     and every pair has p.p' != 0.
// By the last-step lemma (notebook/27) this says: no clash with at most J+1 derived 1s at angles <= LDEG.
// Interval arithmetic in doubles, every operation widened outward (relative 2^-51 + 1e-290; sin, cos by 1e-14 in addition).
// A derived point c with unit parents a, b (b replaced by -b if a.b < 0; tau = |a.b| > 0 is checked in every box):
//     c = [ sqrt(tau) ((1 + cos psi) a + (1 - cos psi) b) + sin psi (a x b) ] / sqrt(4 tau + sin^2 psi (1 - tau)^2),  psi in [0, 2 pi]
// (notebook/27).  For the first derived point psi in [0, pi] (mirror in the plane of v, q).
// Pairs: the dot product must be bounded away from 0 (either sign).  Method per box: natural interval extension, then mean value form.
#include <bits/stdc++.h>
using namespace std;
static const double EPS=ldexp(1.0,-51), TINY=1e-290;
static inline double dn(double x){ return x-fabs(x)*EPS-TINY; } static inline double up(double x){ return x+fabs(x)*EPS+TINY; }
struct I{ double lo,hi; };
static inline I mk(double a,double b){ return I{a,b}; }
static inline I operator+(I a,I b){ return I{dn(a.lo+b.lo),up(a.hi+b.hi)}; }
static inline I operator-(I a,I b){ return I{dn(a.lo-b.hi),up(a.hi-b.lo)}; }
static inline I operator-(I a){ return I{-a.hi,-a.lo}; }
static inline I operator*(I a,I b){ double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi; return I{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))}; }
static inline I sq(I a){ if(a.lo>=0) return I{dn(a.lo*a.lo),up(a.hi*a.hi)}; if(a.hi<=0) return I{dn(a.hi*a.hi),up(a.lo*a.lo)}; double m=max(-a.lo,a.hi); return I{0,up(m*m)}; }
static bool FAIL; // set when an operation is outside its domain: the box must be split
static inline I isqrt(I a){ if(!(a.lo>1e-12)){ FAIL=true; return I{1,1}; } return I{dn(sqrt(a.lo)),up(sqrt(a.hi))}; }
static inline I inv(I a){ if(!(a.lo>1e-12)){ FAIL=true; return I{1,1}; } return I{dn(1/a.hi),up(1/a.lo)}; } // positive only
static const double PAD=1e-14;
static const double PI_=3.14159265358979323846;
static inline bool near(I a,double c){ return a.lo<=c+1e-9&&a.hi>=c-1e-9; }
static inline I icos(I a){ // a within [0, 6.2832]
  double x=cos(a.lo),y=cos(a.hi); double l=min(x,y)-PAD,h=max(x,y)+PAD; if(near(a,PI_)) l=-1; if(near(a,0)||near(a,2*PI_)) h=1; return I{max(l,-1.0),min(h,1.0)}; }
static inline I isin(I a){ // a within [0, 6.2832]
  double x=sin(a.lo),y=sin(a.hi); double l=min(x,y)-PAD,h=max(x,y)+PAD; if(near(a,PI_/2)) h=1; if(near(a,1.5*PI_)) l=-1; return I{max(l,-1.0),min(h,1.0)}; }
// forward differentiation with interval gradients
const int NV=7; int nv;
struct D{ I v; I g[NV]; };
static inline D operator+(const D&a,const D&b){ D r; r.v=a.v+b.v; for(int i=0;i<nv;i++) r.g[i]=a.g[i]+b.g[i]; return r; }
static inline D operator-(const D&a,const D&b){ D r; r.v=a.v-b.v; for(int i=0;i<nv;i++) r.g[i]=a.g[i]-b.g[i]; return r; }
static inline D operator*(const D&a,const D&b){ D r; r.v=a.v*b.v; for(int i=0;i<nv;i++) r.g[i]=a.g[i]*b.v+a.v*b.g[i]; return r; }
static inline D sq(const D&a){ D r; r.v=sq(a.v); I t=a.v+a.v; for(int i=0;i<nv;i++) r.g[i]=t*a.g[i]; return r; }
static inline D rsqrt(const D&a){ // 1/sqrt(a), derivative -1/2 a^(-3/2)
  D r; I s=isqrt(a.v); I w=inv(s); r.v=w; I d=-(w*w*w)*mk(0.5,0.5); for(int i=0;i<nv;i++) r.g[i]=d*a.g[i]; return r; }
static inline D scale(const D&a,I c){ D r; r.v=a.v*c; for(int i=0;i<nv;i++) r.g[i]=a.g[i]*c; return r; }
static inline I rsqrt(I a){ return inv(isqrt(a)); }
static inline D cst(D*, double c){ D r; r.v=mk(c,c); for(int i=0;i<nv;i++) r.g[i]=mk(0,0); return r; }
static inline I cst(I*, double c){ return mk(c,c); }
static inline I val(const I&a){ return a; } static inline I val(const D&a){ return a.v; }
template<class S> struct V3{ S x[3]; };
template<class S> S dot(const V3<S>&a,const V3<S>&b){ return a.x[0]*b.x[0]+a.x[1]*b.x[1]+a.x[2]*b.x[2]; }
template<class S> V3<S> cross(const V3<S>&a,const V3<S>&b){ return V3<S>{{a.x[1]*b.x[2]-a.x[2]*b.x[1],a.x[2]*b.x[0]-a.x[0]*b.x[2],a.x[0]*b.x[1]-a.x[1]*b.x[0]}}; }
int J; int par[8][2]; // point i (2..J+1) has parents par[i][0], par[i][1]
template<class S> V3<S> derive(const V3<S>&a,const V3<S>&b0,const S&cs,const S&sn){
  S tau=dot(a,b0); V3<S> b=b0; I tv=val(tau); S z=cst((S*)0,0.0), o=cst((S*)0,1.0);
  if(tv.lo>1e-9){} else if(tv.hi<-1e-9){ tau=z-tau; for(int k=0;k<3;k++) b.x[k]=z-b.x[k]; } else { FAIL=true; return a; }
  S rt=tau*rsqrt(tau); // sqrt(tau)
  V3<S> n=cross(a,b); V3<S> f; for(int k=0;k<3;k++) f.x[k]=rt*((a.x[k]+b.x[k])+cs*(a.x[k]-b.x[k]))+sn*n.x[k];
  S four=cst((S*)0,4.0); S m=rsqrt(four*tau+sq(sn)*sq(o-tau)); for(int k=0;k<3;k++) f.x[k]=f.x[k]*m; return f; }
template<class S> S Wfun(const V3<S>&p,const V3<S>&q,const V3<S>&g){ S a=dot(p,q),b=dot(p,g),c=dot(q,g); S d=dot(p,cross(q,g)); S four=cst((S*)0,4.0); return four*a*b*c-sq(d); }
// objective: obj[0..2] points; obj[2] = -1 for a pair
int obj[3];
template<class S> S objective(const vector<V3<S>>&P){ if(obj[2]<0) return dot(P[obj[0]],P[obj[1]]); return Wfun(P[obj[0]],P[obj[1]],P[obj[2]]); }
struct Box{ double lo[NV],hi[NV]; };
long nbox, maxbox; int maxdepth; double minmargin; int splitdim; bool overflow;
template<class S> bool build(vector<V3<S>>&P,const S&ct,const S&st,const vector<S>&cs,const vector<S>&sn){
  S z=cst((S*)0,0.0), o=cst((S*)0,1.0); P[0]=V3<S>{{o,z,z}}; P[1]=V3<S>{{ct,st,z}}; FAIL=false;
  for(int i=2;i<J+2;i++){ P[i]=derive<S>(P[par[i][0]],P[par[i][1]],cs[i],sn[i]); if(FAIL) return false; } return true; }
bool check(const Box&B){
  nv=J+1; bool pair=obj[2]<0; splitdim=-1;
  { vector<V3<I>> P(J+2); I t=mk(B.lo[0],B.hi[0]); vector<I> cs(J+2),sn(J+2); for(int i=2;i<J+2;i++){ I ph=mk(B.lo[i-1],B.hi[i-1]); cs[i]=icos(ph); sn[i]=isin(ph); }
    if(build<I>(P,icos(t),isin(t),cs,sn)){ I w=objective<I>(P); if(w.lo>0){ minmargin=min(minmargin,w.lo); return true; } if(pair&&w.hi<0){ minmargin=min(minmargin,-w.hi); return true; } } }
  double mid[NV]; for(int i=0;i<nv;i++) mid[i]=0.5*(B.lo[i]+B.hi[i]);
  I w0; { vector<V3<I>> P(J+2); I t=mk(mid[0],mid[0]); vector<I> cs(J+2),sn(J+2); for(int i=2;i<J+2;i++){ I ph=mk(mid[i-1],mid[i-1]); cs[i]=icos(ph); sn[i]=isin(ph); }
    if(!build<I>(P,icos(t),isin(t),cs,sn)) return false; w0=objective<I>(P); if(!(w0.lo>0||(pair&&w0.hi<0))) return false; }
  { vector<V3<D>> P(J+2); I t=mk(B.lo[0],B.hi[0]); D ct,st; ct.v=icos(t); st.v=isin(t); for(int i=0;i<nv;i++){ ct.g[i]=i==0?-st.v:mk(0,0); st.g[i]=i==0?ct.v:mk(0,0); }
    vector<D> cs(J+2),sn(J+2); for(int i=2;i<J+2;i++){ I ph=mk(B.lo[i-1],B.hi[i-1]); cs[i].v=icos(ph); sn[i].v=isin(ph); for(int k=0;k<nv;k++){ cs[i].g[k]=k==i-1?-sn[i].v:mk(0,0); sn[i].g[k]=k==i-1?cs[i].v:mk(0,0); } }
    if(!build<D>(P,ct,st,cs,sn)) return false;
    D w=objective<D>(P); double dev=0; double worst=-1; int wd=-1;
    for(int i=0;i<nv;i++){ double r=up(max(B.hi[i]-mid[i],mid[i]-B.lo[i])); double gm=max(fabs(w.g[i].lo),fabs(w.g[i].hi)); double c=up(gm*r); dev=up(dev+c); if(c>worst){worst=c;wd=i;} }
    double lb=dn(w0.lo-dev), ub=up(w0.hi+dev);
    if(lb>0){ minmargin=min(minmargin,lb); return true; } if(pair&&ub<0){ minmargin=min(minmargin,-ub); return true; } splitdim=wd; return false; } }

// ---- triple with the last point eliminated ----
template<class S> bool coeffs(const vector<V3<S>>&P,S*u,S*v,S*w,S&tau0){ // P[0..J] built; last point J+1 has parents par[J+1]
  V3<S> a=P[par[J+1][0]], b=P[par[J+1][1]]; S tau=dot(a,b); I tv=val(tau); S z=cst((S*)0,0.0);
  if(tv.lo>1e-9){} else if(tv.hi<-1e-9){ tau=z-tau; for(int k=0;k<3;k++) b.x[k]=z-b.x[k]; } else return false;
  FAIL=false; S rt=tau*rsqrt(tau); if(FAIL) return false; V3<S> A,Bv,C=cross(a,b); for(int k=0;k<3;k++){ A.x[k]=rt*(a.x[k]+b.x[k]); Bv.x[k]=rt*(a.x[k]-b.x[k]); }
  const V3<S>&p=P[obj[0]],&q=P[obj[1]]; V3<S> n=cross(p,q); tau0=dot(p,q);
  u[0]=dot(p,A); u[1]=dot(p,Bv); u[2]=dot(p,C); v[0]=dot(q,A); v[1]=dot(q,Bv); v[2]=dot(q,C); w[0]=dot(n,A); w[1]=dot(n,Bv); w[2]=dot(n,C); return true; }
long nskip=0; bool NOPAIRS=false; bool MONO=false; long nmono=0; int DMIN=5; double BF=0.5; // heuristics only (when to give up the inner loop): no effect on soundness
struct Inner{ D u[3],v[3],w[3],tau0; I um[3],vm[3],wm[3],tau0m; double r[NV]; int worst; long cnt; };
bool inner(Inner&X,double lo,double hi,int depth){
  X.cnt++; I ps=mk(lo,hi); I cs=icos(ps), sn=isin(ps);
  D U=X.u[0]+scale(X.u[1],cs)+scale(X.u[2],sn), V=X.v[0]+scale(X.v[1],cs)+scale(X.v[2],sn), Wd=X.w[0]+scale(X.w[1],cs)+scale(X.w[2],sn);
  D four=cst((D*)0,4.0); D G=four*X.tau0*U*V-sq(Wd);
  if(G.v.lo>0){ minmargin=min(minmargin,G.v.lo); return true; }
  if(MONO&&G.g[0].hi<=0){ nmono++; return true; }
  double pm=0.5*(lo+hi); I pmi=mk(pm,pm); I cm=icos(pmi), sm=isin(pmi);
  I Um=X.um[0]+X.um[1]*cm+X.um[2]*sm, Vm=X.vm[0]+X.vm[1]*cm+X.vm[2]*sm, Wm=X.wm[0]+X.wm[1]*cm+X.wm[2]*sm;
  I Gm=mk(4,4)*X.tau0m*Um*Vm-sq(Wm); if(!(Gm.lo>0)){ X.worst=-1; return false; }
  double devO=0,wo=-1; int wd=-1; for(int i=0;i<nv;i++){ double gm=max(fabs(G.g[i].lo),fabs(G.g[i].hi)); double c=up(gm*X.r[i]); devO=up(devO+c); if(c>wo){wo=c;wd=i;} }
  I dU=X.u[2].v*cs-X.u[1].v*sn, dV=X.v[2].v*cs-X.v[1].v*sn, dW=X.w[2].v*cs-X.w[1].v*sn;
  I dG=mk(4,4)*X.tau0.v*(dU*V.v+U.v*dV)-mk(2,2)*Wd.v*dW; double rp=up(max(hi-pm,pm-lo)); double devP=up(max(fabs(dG.lo),fabs(dG.hi))*rp);
  double lb=dn(dn(Gm.lo-devO)-devP); if(lb>0){ minmargin=min(minmargin,lb); return true; }
  if(depth>=14||(depth>=DMIN&&devO>=BF*Gm.lo)){ X.worst=wd; return false; }
  return inner(X,lo,pm,depth+1)&&inner(X,pm,hi,depth+1); }
long ninner;
static inline void tighten(D&x,const I&m,const double*r,bool unit){ double dev=0; for(int j=0;j<nv;j++) dev=up(dev+up(max(fabs(x.g[j].lo),fabs(x.g[j].hi))*r[j]));
  double lo=dn(m.lo-dev), hi=up(m.hi+dev); if(unit){ lo=max(lo,-1.0); hi=min(hi,1.0); } if(lo>x.v.lo) x.v.lo=lo; if(hi<x.v.hi) x.v.hi=hi; }
bool checkTriple(const Box&B){ // outer variables 0..J-1 (t and psi of the points 2..J); psi of the last point: B.lo[J]..B.hi[J], inner loop
  nv=J; splitdim=-1; Inner X; X.cnt=0; double mid[NV]; for(int i=0;i<nv;i++){ mid[i]=0.5*(B.lo[i]+B.hi[i]); X.r[i]=up(max(B.hi[i]-mid[i],mid[i]-B.lo[i])); }
  int JJ=J; vector<V3<I>> PM(JJ+1);
  { J=JJ-1; I t=mk(mid[0],mid[0]); vector<I> cs(JJ+2),sn(JJ+2); for(int i=2;i<JJ+1;i++){ I ph=mk(mid[i-1],mid[i-1]); cs[i]=icos(ph); sn[i]=isin(ph); }
    bool ok=build<I>(PM,icos(t),isin(t),cs,sn); J=JJ; if(!ok) return false; if(!coeffs<I>(PM,X.um,X.vm,X.wm,X.tau0m)) return false; }
  { vector<V3<D>> P(JJ+1); I t=mk(B.lo[0],B.hi[0]); D ct,st; ct.v=icos(t); st.v=isin(t); for(int i=0;i<nv;i++){ ct.g[i]=i==0?-st.v:mk(0,0); st.g[i]=i==0?ct.v:mk(0,0); }
    D z=cst((D*)0,0.0), o=cst((D*)0,1.0); P[0]=V3<D>{{o,z,z}}; P[1]=V3<D>{{ct,st,z}};
    for(int i=2;i<JJ+1;i++){ I ph=mk(B.lo[i-1],B.hi[i-1]); D cs,sn; cs.v=icos(ph); sn.v=isin(ph); for(int k=0;k<nv;k++){ cs.g[k]=k==i-1?-sn.v:mk(0,0); sn.g[k]=k==i-1?cs.v:mk(0,0); }
      FAIL=false; P[i]=derive<D>(P[par[i][0]],P[par[i][1]],cs,sn); if(FAIL) return false; for(int k=0;k<3;k++) tighten(P[i].x[k],PM[i].x[k],X.r,true); }
    if(!coeffs<D>(P,X.u,X.v,X.w,X.tau0)) return false;
    for(int k=0;k<3;k++){ tighten(X.u[k],X.um[k],X.r,false); tighten(X.v[k],X.vm[k],X.r,false); tighten(X.w[k],X.wm[k],X.r,false); } tighten(X.tau0,X.tau0m,X.r,true); }
  bool ok=inner(X,B.lo[J],B.hi[J],0); ninner+=X.cnt; if(!ok) splitdim=X.worst; return ok; }
bool prove(const Box&B,int depth){
  if(overflow) return false; nbox++; maxdepth=max(maxdepth,depth); if(nbox>maxbox||depth>200){ overflow=true; return false; }
  bool tri=obj[2]>=0; int ND=tri?J:J+1;
  if(tri?checkTriple(B):check(B)) return true;
  int d=splitdim; if(d<0||d>=ND){ double w=-1; for(int i=0;i<ND;i++){ double x=(B.hi[i]-B.lo[i])*(i==0?2.0:1.0); if(x>w){w=x;d=i;} } }
  double m=0.5*(B.lo[d]+B.hi[d]); Box L=B,R=B; L.hi[d]=m; R.lo[d]=m; return prove(L,depth+1)&&prove(R,depth+1); }
// ---------- problems: configuration + objective, up to renaming ----------
typedef vector<int> Key;
int main(int argc,char**argv){ int JMAX=atoi(argv[1]); double LDEG=atof(argv[2]); maxbox=argc>3?atol(argv[3]):100000000L; int only=argc>4?atoi(argv[4]):-1; long from=argc>5?atol(argv[5]):0; long upto=argc>6?atol(argv[6]):-1; /* problems from..upto-1 are run */ if(getenv("NOPAIRS")) NOPAIRS=true; if(getenv("DMIN")) DMIN=atoi(getenv("DMIN")); if(getenv("BF")) BF=atof(getenv("BF"));
  double PIUP=nextafter(M_PI,4.0); double TH=up(up(LDEG*PIUP/180.0)); set<Key> seen; long nprob=0,nok=0; double t00=clock();
  for(int j=1;j<=JMAX;j++){ // all parent sequences with j derived points
    vector<int> idx(j+2,0); // idx[i] enumerates pairs of {0..i-1}
    vector<vector<array<int,2>>> prs(j+2); for(int i=2;i<j+2;i++) for(int a=0;a<i;a++) for(int b=a+1;b<i;b++) prs[i].push_back({a,b});
    long total=1; for(int i=2;i<j+2;i++) total*=prs[i].size();
    for(long code=0;code<total;code++){ long c=code; int pa[8][2]; for(int i=2;i<j+2;i++){ auto&q=prs[i][c%prs[i].size()]; c/=prs[i].size(); pa[i][0]=q[0]; pa[i][1]=q[1]; }
      // objectives: pairs and triples of points
      vector<array<int,3>> objs; for(int a=0;a<j+2;a++) for(int b=a+1;b<j+2;b++){ objs.push_back({a,b,-1}); for(int g=b+1;g<j+2;g++) objs.push_back({a,b,g}); }
      for(auto&ob:objs){ // every derived point must be a member or an ancestor of a member
        vector<int> used(j+2,0); for(int x:ob) if(x>=0) used[x]=1; for(int i=j+1;i>=2;i--) if(used[i]){ used[pa[i][0]]=1; used[pa[i][1]]=1; } bool all=true; for(int i=2;i<j+2;i++) if(!used[i]) all=false; if(!all) continue;
        // canonical key over renamings of the derived points (keeping parents before children) and the swap of v and q
        Key best; vector<int> perm(j); iota(perm.begin(),perm.end(),0);
        do{ // new label of derived point i (old index i+2) is perm[i]+2
          vector<int> nl(j+2); nl[0]=0; nl[1]=1; for(int i=0;i<j;i++) nl[i+2]=perm[i]+2; bool topo=true; for(int i=2;i<j+2&&topo;i++) for(int s=0;s<2;s++) if(nl[pa[i][s]]>=nl[i]) topo=false; if(!topo) continue;
          for(int sw=0;sw<2;sw++){ auto f=[&](int x){ int y=nl[x]; if(sw&&y<2) y=1-y; return y; }; Key k(2*(j+2)+3,0); for(int i=2;i<j+2;i++){ int a=f(pa[i][0]),b=f(pa[i][1]); if(a>b) swap(a,b); k[2*nl[i]]=a; k[2*nl[i]+1]=b; }
            vector<int> o; for(int x:ob) if(x>=0) o.push_back(f(x)); sort(o.begin(),o.end()); if(o.size()<3) o.push_back(-1); for(int s=0;s<3;s++) k[2*(j+2)+s]=o[s]; if(best.empty()||k<best) best=k; } }while(next_permutation(perm.begin(),perm.end()));
        Key full=best; full.push_back(j); if(!seen.insert(full).second) continue;
        // run the canonical representative
        J=j; for(int i=2;i<j+2;i++){ par[i][0]=best[2*i]; par[i][1]=best[2*i+1]; } for(int s=0;s<3;s++) obj[s]=best[2*(j+2)+s];
        if(NOPAIRS&&obj[2]<0) continue; nprob++; if(only>=0&&nprob-1!=only) continue; if(nprob-1<from||(upto>=0&&nprob-1>=upto)){ nskip++; continue; }
        Box B; B.lo[0]=0; B.hi[0]=TH; for(int i=1;i<=j;i++){ B.lo[i]=0; B.hi[i]=i==1?PIUP:2*PIUP; }
        nbox=0; ninner=0; nmono=0; maxdepth=0; minmargin=9; overflow=false; double t0=clock(); bool ok; long nb1=0;
        if(obj[2]>=0){ Box F=B; F.lo[0]=TH; MONO=false; ok=prove(F,0); nb1=nbox; if(ok){ MONO=true; ok=prove(B,0); MONO=false; } } else ok=prove(B,0); nok+=ok;
        printf("%ld j=%d parents",nprob-1,j); for(int i=2;i<j+2;i++) printf(" (%d,%d)",par[i][0],par[i][1]); printf(" obj %d %d %d : %s boxes %ld (top face %ld) inner %ld mono %ld depth %d margin %.3g  %.2fs\n",obj[0],obj[1],obj[2],ok?"PROVED":"NOT PROVED",nbox,nb1,ninner,nmono,maxdepth,minmargin,(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout); } } }
  if(nskip) printf("(%ld problems outside the range %ld..%ld NOT run here)\n",nskip,from,upto); if(NOPAIRS) printf("(pairs not run: they follow from the triples, notebook/27 section 4)\n"); printf("J<=%d L=%.6f deg (t <= %.17g rad): problems %ld, proved %ld, cpu %.1f s : %s\n",JMAX,LDEG,TH,nprob,nok,(clock()-t00)/CLOCKS_PER_SEC,(nok+nskip==nprob&&only<0)?(nskip?"ALL OF THE RANGE PROVED":"ALL PROVED"):"NOT ALL"); }
