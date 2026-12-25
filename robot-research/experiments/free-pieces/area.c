// area.c: minimise the UNCOVERED AREA (number of uncovered grid points) of N bow-ties (mode 2) or whole bases (mode 1).
// free3.c instead minimises the largest gap (min-max of m), which is a different optimum.
// usage: area N G seed moves mode init|- T0 T1 kick     T in grid points (geometric from T0 to T1); kick = initial random rotation (rad) of every unit
// final best configuration on stdout, progress on stderr
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t s[2];
static inline uint64_t rnd(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double U(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static double gauss(void){double u=U()+1e-300,v=U();return sqrt(-2*log(u))*cos(6.283185307179586*v);}
#define B 9
#define NC (6*B*B)
static int cs[NC+1];static double cc3[NC][3],cS[NC],cK[NC];static int tc[NC],ntc;
static int N,G,mode;static float *X,*Y,*Z;static int32_t *cnt,*in,*nw;static double (*R)[9],(*Rb)[9];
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
// can cell c (centre, radius rho) meet the unit?  cS = sin rho, cK = cos(45 deg - rho)
static inline int meets(const double *r,int c){const double *q=cc3[c];double k=cK[c];
  double p0=r[0]*q[0]+r[1]*q[1]+r[2]*q[2];if(p0>k||p0<(mode==1?-k:-cS[c]))return 0;
  double p1=r[3]*q[0]+r[4]*q[1]+r[5]*q[2];if(p1>k||p1<(mode==1?-k:-cS[c]))return 0;
  double p2=r[6]*q[0]+r[7]*q[1]+r[8]*q[2];return p2<=k&&p2>=-k;}
// new membership of unit with frame r into nw; returns change of the uncovered count
static int trial(const double *ro,const double *r,const int32_t *restrict old,int32_t *restrict nwp,const int32_t *restrict ct){
  const float a=r[0],b=r[1],c=r[2],d=r[3],e=r[4],f=r[5],g=r[6],h=r[7],k=r[8],C=0.70710678118654752f,L=mode==1?-C:0.f;int dE=0;
  const float *restrict x=X,*restrict y=Y,*restrict z=Z;
  ntc=0;for(int cl=0;cl<NC;cl++){if(!(meets(r,cl)||(ro&&meets(ro,cl))))continue;tc[ntc++]=cl;
  for(int u=cs[cl];u<cs[cl+1];u++){float p=a*x[u]+b*y[u]+c*z[u],q=d*x[u]+e*y[u]+f*z[u],w=g*x[u]+h*y[u]+k*z[u];
    int32_t n=(p<=C)&(p>=L)&(q<=C)&(q>=L)&(w<=C)&(w>=-C);nwp[u]=n;
    dE+=(ct[u]==old[u])&(old[u]!=n)?(old[u]-n):0;}}   // no other unit covers u
  return dE;}
int main(int argc,char**argv){
  N=atoi(argv[1]);G=atoi(argv[2]);long seed=atol(argv[3]);double moves=atof(argv[4]);mode=atoi(argv[5]);double T0=atof(argv[7]),T1=atof(argv[8]),kick=atof(argv[9]);
  s[0]=0x9E3779B97F4A7C15ULL*(seed+1);s[1]=0xD1B54A32D192ED03ULL^seed;for(int i=0;i<20;i++)rnd();
  size_t A=((size_t)G*4+127)/64*64;X=aligned_alloc(64,A);Y=aligned_alloc(64,A);Z=aligned_alloc(64,A);cnt=aligned_alloc(64,A);nw=aligned_alloc(64,A);in=aligned_alloc(64,A*N);memset(cnt,0,A);memset(in,0,A*N);size_t S=A/4;
  for(int i=0;i<G;i++){double z=1-(2*i+1.0)/G,r=sqrt(1-z*z),ph=i*2.39996322972865332;double p[3]={r*cos(ph),r*sin(ph),z};cs[cellof(p)+1]++;}
  for(int c=0;c<NC;c++)cs[c+1]+=cs[c];
  {int pos[NC];memcpy(pos,cs,sizeof pos);for(int i=0;i<G;i++){double z=1-(2*i+1.0)/G,r=sqrt(1-z*z),ph=i*2.39996322972865332;double p[3]={r*cos(ph),r*sin(ph),z};int k=pos[cellof(p)]++;X[k]=p[0];Y[k]=p[1];Z[k]=p[2];}}
  for(int c=0;c<NC;c++){double v[3]={0,0,0};for(int k=cs[c];k<cs[c+1];k++){v[0]+=X[k];v[1]+=Y[k];v[2]+=Z[k];}double n=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);for(int t=0;t<3;t++)cc3[c][t]=v[t]/n;
    double mn=1;for(int k=cs[c];k<cs[c+1];k++){double d=cc3[c][0]*X[k]+cc3[c][1]*Y[k]+cc3[c][2]*Z[k];if(d<mn)mn=d;}double rho=acos(mn)+1e-4;cS[c]=sin(rho);cK[c]=cos(0.78539816339744831-rho);}
  R=malloc(sizeof(*R)*N);Rb=malloc(sizeof(*R)*N);
  double id[9]={1,0,0,0,1,0,0,0,1};
  if(strcmp(argv[6],"-")){FILE*f=fopen(argv[6],"r");for(int i=0;i<N;i++)for(int t=0;t<9;t++)if(fscanf(f,"%lf",&R[i][t])!=1){fprintf(stderr,"bad init\n");return 1;}fclose(f);
    for(int i=0;i<N;i++){double o[9];perturb(R[i],kick,o);memcpy(R[i],o,sizeof o);}}
  else for(int i=0;i<N;i++){perturb(id,50.0,R[i]);}
  int E=G;for(int i=0;i<N;i++){E+=(memset(nw,0,A),trial(0,R[i],in+i*S,nw,cnt));memcpy(in+i*S,nw,A);for(int u=0;u<G;u++)cnt[u]+=nw[u];}
  int best=E;memcpy(Rb,R,sizeof(*R)*N);fprintf(stderr,"start unc %.5f\n",E/(double)G);long acc=0,M=(long)moves;
  for(long it=0;it<M;it++){
    double T=T0*pow(T1/T0,it/moves);int i=rnd()%N;
    if(E>0&&U()<0.6){int ub=-1;for(int t=0;t<500;t++){int u=rnd()%G;if(!cnt[u]){ub=u;break;}}
      if(ub>=0)for(int t=0;t<30;t++){int k=rnd()%N;double cx=(R[k][0]+R[k][3])*0.7071067812,cy=(R[k][1]+R[k][4])*0.7071067812,cz=(R[k][2]+R[k][5])*0.7071067812;
        if(mode==1||cx*X[ub]+cy*Y[ub]+cz*Z[ub]>0.42){i=k;break;}}}
    double nr[9];double pr=U();perturb(R[i],pr<0.01?50.0:0.3*pow(10.0,-3.0*U()),nr);
    int32_t *o=in+i*S;int dE=trial(R[i],nr,o,nw,cnt);
    if(dE<=0||U()<exp(-dE/T)){for(int j=0;j<ntc;j++)for(int u=cs[tc[j]];u<cs[tc[j]+1];u++){cnt[u]+=nw[u]-o[u];o[u]=nw[u];}memcpy(R[i],nr,sizeof nr);E+=dE;acc++;
      if(E<best){best=E;memcpy(Rb,R,sizeof(*R)*N);}}
    if(it%(M/10)==0)fprintf(stderr,"it %ld T %.3f unc %.5f best %.5f acc %ld\n",it,T,E/(double)G,best/(double)G,acc);
  }
  {int e=0;for(int u=0;u<G;u++)e+=!cnt[u];if(e!=E)fprintf(stderr,"BUG count %d %d\n",e,E);}
  fprintf(stderr,"FINAL N %d G %d seed %ld mode %d best %.5f\n",N,G,seed,mode,best/(double)G);
  for(int i=0;i<N;i++){for(int t=0;t<9;t++)printf("%.17g ",Rb[i][t]);printf("\n");}
  return 0;}
