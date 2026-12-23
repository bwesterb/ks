// free3.c: N free UNITS against a Fibonacci grid, bucketed.  A unit is a fixed set of the 8 pieces of a base:
// mode 0 one piece; 1 whole base (8); 2 bow-tie (2 pieces sharing a cusp); 3 ring (4 pieces round one cap);
// 4 tetra (4 pieces, no two sharing a cusp); 5 antipodal pair (2); 6 half-ring (2 bow-ties... see OCT)
// d_i(u) <= 0 iff u in piece i.  m(u) = min_i d_i(u).  E = sum_u pos(m(u)+mu)^2.  mu is raised by dmu whenever E = 0.
// usage: free3 N G seed moves mode init|- T0 mu0 dmu     (final config on stdout)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t s[2];
static inline uint64_t rnd(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double U(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static double gauss(void){double u=U()+1e-300,v=U();return sqrt(-2*log(u))*cos(6.283185307179586*v);}
static const double C=0.70710678118654752440; static const double FAR=0.5;
#define B 10
#define NC (6*B*B)
static int N,G,rigid,mode,loc,nso; static double so[8][3],cv[3],CUTDEG; static double *P; static float *D; static double *m; static int *am; static double (*R)[9];
static int cstart[NC+1]; static double ccen[NC][3], ccos[NC], csin[NC];
static double CUT; // cos of cut angle (free mode)
static inline double dexact(const double *r,const double *p){
  double a0=r[0]*p[0]+r[1]*p[1]+r[2]*p[2],a1=r[3]*p[0]+r[4]*p[1]+r[5]*p[2],a2=r[6]*p[0]+r[7]*p[1]+r[8]*p[2];double d;
  if(mode==1){a0=fabs(a0);a1=fabs(a1);a2=fabs(a2);d=a0-C;if(a1-C>d)d=a1-C;if(a2-C>d)d=a2-C;return d;}
  double best=9;
  for(int k=0;k<nso;k++){double b0=so[k][0]*a0,b1=so[k][1]*a1,b2=so[k][2]*a2;
    d=b0-C; if(b1-C>d)d=b1-C; if(b2-C>d)d=b2-C; if(-b0>d)d=-b0; if(-b1>d)d=-b1; if(-b2>d)d=-b2; if(d<best)best=d;}
  return best;}
static inline void centre(const double *r,double *c){for(int t=0;t<3;t++)c[t]=cv[0]*r[t]+cv[1]*r[3+t]+cv[2]*r[6+t];}
static inline double dval(const double *r,const double *cen,const double *p){
  if(loc){ if(cen[0]*p[0]+cen[1]*p[1]+cen[2]*p[2]<CUT) return FAR; }
  double d=dexact(r,p); return d>FAR?FAR:d;}
static void randrot(double *r){double q[4],n=0;for(int i=0;i<4;i++){q[i]=gauss();n+=q[i]*q[i];}n=sqrt(n);for(int i=0;i<4;i++)q[i]/=n;
  double w=q[0],x=q[1],y=q[2],z=q[3];
  r[0]=1-2*(y*y+z*z);r[1]=2*(x*y-w*z);r[2]=2*(x*z+w*y);r[3]=2*(x*y+w*z);r[4]=1-2*(x*x+z*z);r[5]=2*(y*z-w*x);r[6]=2*(x*z-w*y);r[7]=2*(y*z+w*x);r[8]=1-2*(x*x+y*y);}
static void perturb(const double *r,double sig,double *o){
  double w[3]={gauss()*sig,gauss()*sig,gauss()*sig};double th=sqrt(w[0]*w[0]+w[1]*w[1]+w[2]*w[2])+1e-300;
  double k[3]={w[0]/th,w[1]/th,w[2]/th},c=cos(th),sn=sin(th);
  for(int j=0;j<3;j++){const double *v=r+3*j;double kv=k[0]*v[0]+k[1]*v[1]+k[2]*v[2];
    double cr[3]={k[1]*v[2]-k[2]*v[1],k[2]*v[0]-k[0]*v[2],k[0]*v[1]-k[1]*v[0]};
    for(int t=0;t<3;t++)o[3*j+t]=v[t]*c+cr[t]*sn+k[t]*kv*(1-c);}
  double *a=o,*b=o+3,*cc=o+6;double n=sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2]);for(int t=0;t<3;t++)a[t]/=n;
  double ab=a[0]*b[0]+a[1]*b[1]+a[2]*b[2];for(int t=0;t<3;t++)b[t]-=ab*a[t];n=sqrt(b[0]*b[0]+b[1]*b[1]+b[2]*b[2]);for(int t=0;t<3;t++)b[t]/=n;
  cc[0]=a[1]*b[2]-a[2]*b[1];cc[1]=a[2]*b[0]-a[0]*b[2];cc[2]=a[0]*b[1]-a[1]*b[0];}
static int cellof(const double *p){double ax=fabs(p[0]),ay=fabs(p[1]),az=fabs(p[2]);int f;double u,v;
  if(ax>=ay&&ax>=az){f=p[0]>0?0:1;u=p[1]/ax;v=p[2]/ax;}else if(ay>=az){f=p[1]>0?2:3;u=p[0]/ay;v=p[2]/ay;}else{f=p[2]>0?4:5;u=p[0]/az;v=p[1]/az;}
  int a=(int)((atan(u)*1.2732395447351628+1)*0.5*B),b=(int)((atan(v)*1.2732395447351628+1)*0.5*B);if(a>=B)a=B-1;if(b>=B)b=B-1;if(a<0)a=0;if(b<0)b=0;return (f*B+a)*B+b;}
static double mu;
static inline double EF(double mm){double x=mm+mu;return x>0?x*x:0.0;}
int main(int argc,char**argv){
  N=atoi(argv[1]);G=atoi(argv[2]);long seed=atol(argv[3]);double moves=atof(argv[4]);mode=atoi(argv[5]);rigid=!0;
  {static const int OCT[7][9]={{1,7},{0},{2,7,6},{4,7,6,5,4},{4,7,4,2,1},{2,7,0},{0}}; // octant code: bit2 = sign of a0 positive, bit1 a1, bit0 a2
   nso=OCT[mode][0];for(int k=0;k<nso;k++){int o=OCT[mode][k+1];so[k][0]=(o&4)?1:-1;so[k][1]=(o&2)?1:-1;so[k][2]=(o&1)?1:-1;}
   loc=0;CUTDEG=40;cv[0]=cv[1]=cv[2]=0.57735026918962576;
   if(mode==0)loc=1; if(mode==2){loc=1;CUTDEG=65;cv[0]=cv[1]=0.70710678118654752;cv[2]=0;}
   rigid=!loc;}
  double Tmp0=atof(argv[7]);mu=-atof(argv[8]);double dmu=atof(argv[9]);
  CUT=cos(CUTDEG/57.29577951308232);
  s[0]=0x9E3779B97F4A7C15ULL*(seed+1);s[1]=0xD1B54A32D192ED03ULL^seed;for(int i=0;i<20;i++)rnd();
  P=malloc(sizeof(double)*3*G);{double *Q=malloc(sizeof(double)*3*G);int *cl=malloc(sizeof(int)*G);int cnt[NC+1];memset(cnt,0,sizeof cnt);
    for(int i=0;i<G;i++){double z=1-(2*i+1.0)/G,r=sqrt(1-z*z),ph=i*2.39996322972865332;Q[3*i]=r*cos(ph);Q[3*i+1]=r*sin(ph);Q[3*i+2]=z;cl[i]=cellof(Q+3*i);cnt[cl[i]]++;}
    cstart[0]=0;for(int c=0;c<NC;c++)cstart[c+1]=cstart[c]+cnt[c];int pos[NC];memcpy(pos,cstart,sizeof pos);
    for(int i=0;i<G;i++){int k=pos[cl[i]]++;memcpy(P+3*k,Q+3*i,3*sizeof(double));}
    for(int c=0;c<NC;c++){double v[3]={0,0,0};for(int k=cstart[c];k<cstart[c+1];k++)for(int t=0;t<3;t++)v[t]+=P[3*k+t];double n=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2])+1e-300;for(int t=0;t<3;t++)ccen[c][t]=v[t]/n;
      double mn=1;for(int k=cstart[c];k<cstart[c+1];k++){double d=P[3*k]*ccen[c][0]+P[3*k+1]*ccen[c][1]+P[3*k+2]*ccen[c][2];if(d<mn)mn=d;}
      double rad=acos(mn>1?1:mn)+1e-9;double a=CUTDEG/57.29577951308232+rad;if(a>3.14159)a=3.14159;ccos[c]=cos(a);csin[c]=0;}
    free(Q);free(cl);}
  R=malloc(sizeof(*R)*N);D=malloc(sizeof(float)*(size_t)N*G);m=malloc(sizeof(double)*G);am=malloc(sizeof(int)*G);
  for(int i=0;i<N;i++)randrot(R[i]);
  if(strcmp(argv[6],"-")){FILE*f=fopen(argv[6],"r");for(int i=0;i<N;i++)for(int t=0;t<9;t++)if(fscanf(f,"%lf",&R[i][t])!=1){fprintf(stderr,"bad init\n");return 1;}fclose(f);}
  for(int i=0;i<N;i++){double cen[3];centre(R[i],cen);for(int u=0;u<G;u++)D[(size_t)i*G+u]=dval(R[i],cen,P+3*u);}
  for(int u=0;u<G;u++){double b=9;int bi=0;for(int i=0;i<N;i++)if(D[(size_t)i*G+u]<b){b=D[(size_t)i*G+u];bi=i;}m[u]=b;am[u]=bi;}
  double E=0;for(int u=0;u<G;u++)E+=EF(m[u]);
  int *tl=malloc(sizeof(int)*G);float *od=malloc(sizeof(float)*G);double *om=malloc(sizeof(double)*G);int *oam=malloc(sizeof(int)*G);
  long acc=0;double bestmu=mu;
  for(long it=0;it<(long)moves;it++){
    double frac=it/moves;
    if(E<=0){mu+=dmu;E=0;for(int u=0;u<G;u++)E+=EF(m[u]);bestmu=mu;continue;}
    int i=rnd()%N;double nr[9];double pr=U();
    if(pr<0.6){ // pick a piece near a bad point
      int ub=-1;for(int t=0;t<200;t++){int u=rnd()%G;if(m[u]+mu>0){ub=u;break;}}
      if(ub>=0){const double *p=P+3*ub;int best=-1;double bc=-2;int tries=0;
        for(int t=0;t<12;t++){int k=rnd()%N;double cen[3];centre(R[k],cen);double c;
          if(rigid){c=U();} else c=cen[0]*p[0]+cen[1]*p[1]+cen[2]*p[2];
          if(c>0.62&&U()<0.5){best=k;break;} if(c>bc){bc=c;best=k;} tries++;}
        i=best;}
    }
    double sig=0.25*pow(10.0,-3.7*U()); perturb(R[i],sig,nr);
    double oc[3],nc[3];centre(R[i],oc);centre(nr,nc);
    int nt=0;double nE=E;float *Di=D+(size_t)i*G;
    for(int c=0;c<NC;c++){
      if(!rigid){double d1=ccen[c][0]*oc[0]+ccen[c][1]*oc[1]+ccen[c][2]*oc[2],d2=ccen[c][0]*nc[0]+ccen[c][1]*nc[1]+ccen[c][2]*nc[2];if(d1<ccos[c]&&d2<ccos[c])continue;}
      for(int u=cstart[c];u<cstart[c+1];u++){
        float d=dval(nr,nc,P+3*u);float o=Di[u];if(d==o)continue;
        tl[nt]=u;od[nt]=o;om[nt]=m[u];oam[nt]=am[u];nt++;Di[u]=d;
        if(am[u]==i){ if(d<=o){nE+=EF(d)-EF(m[u]);m[u]=d;} else {double b=d;int bi=i;for(int k=0;k<N;k++){float x=D[(size_t)k*G+u];if(x<b){b=x;bi=k;}}nE+=EF(b)-EF(m[u]);m[u]=b;am[u]=bi;} }
        else if(d<m[u]){nE+=EF(d)-EF(m[u]);m[u]=d;am[u]=i;}
      }}
    double Tmp=Tmp0*(1-frac)*(1-frac);
    if(nE<=E || (Tmp>0&&U()<exp(-(nE-E)/Tmp))){memcpy(R[i],nr,sizeof nr);E=nE;acc++;if((acc&0x3fff)==0){E=0;for(int u=0;u<G;u++)E+=EF(m[u]);}}
    else {for(int k=0;k<nt;k++){int u=tl[k];Di[u]=od[k];m[u]=om[k];am[u]=oam[k];}}
    if(it%5000000==0){double g=-9;int unc=0;for(int u=0;u<G;u++){if(m[u]>g)g=m[u];if(m[u]>0)unc++;}
      fprintf(stderr,"it %ld mu %.4f E %.3e maxm %.4f unc %.4f acc %ld\n",it,-mu,E,g,unc/(double)G,acc);}
  }
  double g=-9;int unc=0;for(int u=0;u<G;u++){if(m[u]>g)g=m[u];if(m[u]>0)unc++;}
  fprintf(stderr,"FINAL N %d G %d seed %ld rigid %d margin_reached %.4f maxm %.5f unc %.5f\n",N,G,seed,rigid,bestmu-dmu,g,unc/(double)G);
  for(int i=0;i<N;i++){for(int t=0;t<9;t++)printf("%.17g ",R[i][t]);printf("\n");}
  return 0;}
