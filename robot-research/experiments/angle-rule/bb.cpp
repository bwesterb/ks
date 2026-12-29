// SP/bb.cpp  --  certified lower bound for THETA(k):  no configuration with at most k derived 1s clashes when the
// starting angle theta is < tau.   Interval arithmetic (every operation rounded outward by padding), branch and bound.
//
// Configuration (PROOF.md section 2): unit vectors x0 = v, x1 = q, x2 = c1, ..., x_{m+1} = c_m; c_j has two parents p, p' among the
// earlier ones and (c_j.p)(c_j.p') = p.p'.  c1 has parents v, q.  Parametrisation: c1 = (0,0,1), v = (sin a,0,cos a),
// q = (0,sin b,cos b), 0 <= a <= b < 90 degrees (right angle at c1; reflections; exchange of v and q), cos theta = cos a cos b;
// c_j = normalised  p' - (p'.y) y,  y = cos(phi) e1(p) + sin(phi) e2(p), e1(p) = (0,pz,-py)/sqrt(py^2+pz^2), e2 = p x e1,
// phi in [0,180] degrees, p = the parent with the lower index, sign of p chosen with pz > 0.
// Clash test (Lemma P): a further point c with parents p, p' orthogonal to x exists iff
//     sqrt((1-al^2)(1-be^2)) >= |t| + sgn(t) al be,     t = p.p', al = x.p, be = x.p'.
// A box is CERTIFIED if for all pairs of points the interval of the inner product excludes 0 and for all triples the
// test fails strictly.   With m = k-1 derived points this proves: no clash with <= k derived 1s inside the box.
// usage: bb k tau_degrees [maxdepth] [first last]      (parent sequences first..last-1 only)
//    or: bb k uNUM/DEN ...   region cos^2 theta >= NUM/DEN  (proves: cos^2 of the angle of a clash with <= k derived 1s is < NUM/DEN)
#include <bits/stdc++.h>
using namespace std;
struct I{double lo,hi;};
static inline double dn(double x){return x-(fabs(x)*2.3e-16+1e-300);} static inline double up(double x){return x+(fabs(x)*2.3e-16+1e-300);}
static inline I mk(double a,double b){return {a,b};}
static inline I operator+(I a,I b){return {dn(a.lo+b.lo),up(a.hi+b.hi)};}
static inline I operator-(I a,I b){return {dn(a.lo-b.hi),up(a.hi-b.lo)};}
static inline I operator-(I a){return {-a.hi,-a.lo};}
static inline I operator*(I a,I b){double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi; return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I sq(I a){double p=a.lo*a.lo,q=a.hi*a.hi; if(a.lo<=0&&a.hi>=0) return {0,up(max(p,q))}; return {dn(min(p,q)),up(max(p,q))};}
static inline I isqrt(I a){return {dn(sqrt(max(a.lo,0.0))),up(sqrt(max(a.hi,0.0)))};}      // a.hi >= 0 assumed by callers
static inline I idiv(I a,I b){ /* b.lo > 0 */ I r={dn(1/b.hi),up(1/b.lo)}; return a*r;}
// cos and sin of an interval: value at the midpoint, first-order term, second-order remainder, libm error padded by 1e-14
static inline I icos(I x){double m=0.5*(x.lo+x.hi),r=up(0.5*(x.hi-x.lo))+1e-15,c=cos(m),s=fabs(sin(m)),e=s*r+0.5*r*r+1e-14; return {max(-1.0,c-e),min(1.0,c+e)};}
static inline I isin(I x){double m=0.5*(x.lo+x.hi),r=up(0.5*(x.hi-x.lo))+1e-15,s=sin(m),c=fabs(cos(m)),e=c*r+0.5*r*r+1e-14; return {max(-1.0,s-e),min(1.0,s+e)};}
struct V{I x,y,z;};
static inline I dot(const V&a,const V&b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static inline V cross(const V&a,const V&b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
static inline I clip1(I a){return {max(a.lo,-1.0),min(a.hi,1.0)};}
int k,m; vector<array<int,2>> par;   // par[j] for point j+2 (j = 0..m-1); par[0] = {0,1}
double PI=3.14159265358979323846, costau; bool umode=false; double U;
// returns 1 certified, 0 undecided, 2 outside the region
int test(const I*bx){
    I a=bx[0],b=bx[1];
    if(a.lo>b.hi) return 2;
    { I ca=icos(mk(a.lo,a.lo)),cb=icos(mk(b.lo,b.lo)); I t=ca*cb; if(umode){ if(sq(t).hi<U) return 2; } else if(t.hi<costau) return 2; }   // cos decreasing on [0,pi/2]: largest cos theta of the box
    V P[8]; int np=m+2;
    P[0]={isin(a),mk(0,0),icos(a)}; P[1]={mk(0,0),isin(b),icos(b)}; P[2]={mk(0,0),mk(0,0),mk(1,1)};
    for(int j=1;j<m;j++){
        const V&p=P[par[j][0]]; const V&q=P[par[j][1]];
        if(p.z.lo<=0) return 0;
        I d=isqrt(sq(p.y)+sq(p.z)); if(d.lo<=0) return 0;
        V e1={mk(0,0),idiv(p.z,d),idiv(-p.y,d)}; e1.y=clip1(e1.y); e1.z=clip1(e1.z);
        V e2=cross(p,e1); e2.x=clip1(e2.x); e2.y=clip1(e2.y); e2.z=clip1(e2.z);
        I c=icos(bx[j+1]),s=isin(bx[j+1]);
        V y={c*e1.x+s*e2.x,c*e1.y+s*e2.y,c*e1.z+s*e2.z}; y.x=clip1(y.x); y.y=clip1(y.y); y.z=clip1(y.z);
        I qy=clip1(dot(q,y));
        V w={q.x-qy*y.x,q.y-qy*y.y,q.z-qy*y.z};
        I n2=mk(1,1)-sq(qy); if(n2.lo<=0) return 0;       // |w|^2 = 1 - (q.y)^2 exactly (q, y unit)
        I n=isqrt(n2);
        V cc={clip1(idiv(w.x,n)),clip1(idiv(w.y,n)),clip1(idiv(w.z,n))};
        if(cc.z.lo>0) P[j+2]=cc; else if(cc.z.hi<0) P[j+2]={-cc.x,-cc.y,-cc.z}; else return 0;
    }
    I G[8][8];
    for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){ I g=clip1(dot(P[i],P[j])); if(g.lo<=0&&g.hi>=0) return 0; G[i][j]=G[j][i]=g; }
    for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){
        I t=G[i][j]; bool neg=t.hi<0; I at=neg?-t:t;
        for(int x=0;x<np;x++){ if(x==i||x==j) continue;
            I al=G[x][i],be=G[x][j]; I ab=al*be; I L=at+(neg?-ab:ab);
            if(L.lo<=0) return 0;
            I ra=mk(1,1)-sq(al),rb=mk(1,1)-sq(be); ra.lo=max(ra.lo,0.0); rb.lo=max(rb.lo,0.0); ra.hi=max(ra.hi,0.0); rb.hi=max(rb.hi,0.0);
            if(dn(L.lo*L.lo)<=(ra*rb).hi) return 0;
        }
    }
    return 1;
}
long long nb,ncert,nout; int maxd,MAXD=60; bool fail;
void rec(I*bx,int depth){
    nb++; if(depth>maxd) maxd=depth;
    int r=test(bx); if(r==1){ncert++;return;} if(r==2){nout++;return;}
    if(depth>=MAXD){ if(!fail){ fail=true; fprintf(stderr,"UNDECIDED box at depth %d:",depth); for(int i=0;i<=m;i++) fprintf(stderr," [%.6f,%.6f]",bx[i].lo*180/PI,bx[i].hi*180/PI); fprintf(stderr,"\n"); } return; }
    int d=0; double w=-1; for(int i=0;i<=m;i++){ double u=(bx[i].hi-bx[i].lo)*(i<2?1.5:1.0); if(u>w){w=u;d=i;} }
    I c[8]; memcpy(c,bx,sizeof(I)*8); double mid=0.5*(bx[d].lo+bx[d].hi);
    c[d].hi=mid; rec(c,depth+1); if(fail) return; c[d]=bx[d]; c[d].lo=mid; rec(c,depth+1);
}
// canonical form of a parent sequence under reordering of the derived points
vector<array<int,2>> canon(const vector<array<int,2>>&s){
    int mm=s.size(); vector<int> perm(mm); iota(perm.begin(),perm.end(),0); vector<array<int,2>> best; bool have=false;
    do{ // perm[newpos] = old derived index ; need parents earlier
        vector<int> pos(mm); for(int i=0;i<mm;i++) pos[perm[i]]=i; bool ok=true; vector<array<int,2>> t(mm);
        for(int i=0;i<mm&&ok;i++){ int o=perm[i]; array<int,2> q; for(int e=0;e<2;e++){ int x=s[o][e]; if(x>=2){ int np=pos[x-2]; if(np>=i) ok=false; x=np+2; } q[e]=x; } if(q[0]>q[1]) swap(q[0],q[1]); t[i]=q; }
        if(ok&&(!have||t<best)){best=t;have=true;}
    }while(next_permutation(perm.begin(),perm.end()));
    return best;
}
int main(int argc,char**argv){
    k=atoi(argv[1]); double tau; if(argv[2][0]=='u'){ umode=true; long nu,de; sscanf(argv[2]+1,"%ld/%ld",&nu,&de); U=dn(dn((double)nu/(double)de)); tau=acos(sqrt(U))*180/PI+1e-6; printf("region cos^2 theta >= %ld/%ld (double used: %.17g)\n",nu,de,U); } else tau=atof(argv[2]); if(argc>3) MAXD=atoi(argv[3]); int first=0,last=1<<30; if(argc>5){first=atoi(argv[4]);last=atoi(argv[5]);}
    m=k-1; costau=cos(tau*PI/180)-1e-12;      // region: cos a cos b >= cos tau (slightly enlarged)
    vector<vector<array<int,2>>> seqs; vector<array<int,2>> cur={{0,1}};
    function<void()> gen=[&](){ if((int)cur.size()==m){ if(canon(cur)==cur) seqs.push_back(cur); return; } int np=cur.size()+2; for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){ cur.push_back({i,j}); gen(); cur.pop_back(); } };
    gen();
    printf("k = %d, tau = %.4f degrees, %d parent sequences of length %d, %d parameters\n",k,tau,(int)seqs.size(),m,m+1);
    long long tb=0; bool allok=true; clock_t t0=clock();
    for(int s=first;s<(int)seqs.size()&&s<last;s++){
        par=seqs[s]; nb=ncert=nout=0; maxd=0; fail=false;
        I bx[8]; bx[0]=mk(0,tau*PI/180+1e-9); bx[1]=mk(0,tau*PI/180+1e-9); for(int i=2;i<=m;i++) bx[i]=mk(0,PI+1e-9);
        rec(bx,0); tb+=nb; if(fail) allok=false;
        printf("seq %d:",s); for(auto&p:par) printf(" (%d,%d)",p[0],p[1]); printf("  boxes %lld certified %lld outside %lld maxdepth %d %s\n",nb,ncert,nout,maxd,fail?"FAILED":"ok"); fflush(stdout);
    }
    printf("%s  total boxes %lld, CPU %.1f s\n",allok?"ALL CERTIFIED":"NOT CERTIFIED",tb,(double)(clock()-t0)/CLOCKS_PER_SEC);
}
