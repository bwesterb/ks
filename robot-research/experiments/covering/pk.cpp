// peaks of f(u) = min_b max_i <u,v_bi>^2 - 1/2, with multipliers. g++ -O3 -march=native -ffast-math -shared -fPIC
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
#include <array>
using namespace std;
typedef double D; typedef float F;
static vector<F> gx,gy,gz; static vector<int> nb; static int N=0; const int K=8;
extern "C" void setgrid(int n,const D*p,const int*nn){N=n;gx.resize(n);gy.resize(n);gz.resize(n);nb.assign(nn,nn+n*K);
 for(int i=0;i<n;i++){gx[i]=p[3*i];gy[i]=p[3*i+1];gz[i]=p[3*i+2];}}
static void fgrid(int T,const D*V,vector<F>&f){f.assign(N,9.f);static vector<F> m;m.resize(N);
 for(int b=0;b<T;b++){for(int j=0;j<N;j++)m[j]=0;
  for(int i=0;i<3;i++){F a=V[9*b+3*i],c=V[9*b+3*i+1],d=V[9*b+3*i+2];
   for(int j=0;j<N;j++){F s=a*gx[j]+c*gy[j]+d*gz[j];s*=s;m[j]=m[j]>s?m[j]:s;}}
  for(int j=0;j<N;j++)f[j]=f[j]<m[j]?f[j]:m[j];}}
static D fval(int T,const D*V,const D*u,D*s,int*w){D f=9;for(int b=0;b<T;b++){D m=-1;int k=0;for(int i=0;i<3;i++){const D*v=V+9*b+3*i;
  D x=v[0]*u[0]+v[1]*u[1]+v[2]*u[2];x*=x;if(x>m){m=x;k=i;}}if(s){s[b]=m;w[b]=k;}f=min(f,m);}return f-0.5;}
extern "C" D fone(int T,const D*V,const D*u){return fval(T,V,u,0,0);}
// ascend by small LPs. returns value; act: number, bases, rays, lambdas
static D ascend(int T,const D*V,D*u,int&na,int*ab,int*ar,D*al,D r0){
 D s[64];int w[64];D f=fval(T,V,u,s,w);D r=r0;na=0;
 for(int it=0;it<60&&r>1e-11;it++){
  D e1[3],e2[3];D a[3]={fabs(u[0])<.6?1.:0.,fabs(u[0])<.6?0.:1.,0};
  D d=a[0]*u[0]+a[1]*u[1]+a[2]*u[2];D n=0;for(int k=0;k<3;k++){e1[k]=a[k]-d*u[k];n+=e1[k]*e1[k];}n=sqrt(n);for(int k=0;k<3;k++)e1[k]/=n;
  e2[0]=u[1]*e1[2]-u[2]*e1[1];e2[1]=u[2]*e1[0]-u[0]*e1[2];e2[2]=u[0]*e1[1]-u[1]*e1[0];
  // constraints t <= c + gx dx + gy dy ; box as constraints on dx,dy
  D c[70],p[70],q[70];int id[70];int m=0;
  for(int b=0;b<T;b++)if(s[b]-0.5<f+3*r+1e-12){const D*v=V+9*b+3*w[b];D x=v[0]*u[0]+v[1]*u[1]+v[2]*u[2];
   c[m]=s[b]-0.5;p[m]=2*x*(v[0]*e1[0]+v[1]*e1[1]+v[2]*e1[2]);q[m]=2*x*(v[0]*e2[0]+v[1]*e2[1]+v[2]*e2[2]);id[m]=b;m++;}
  // maximise min over box: 2-D LP, incremental cutting: start at box corner optimum by enumerating pairs (ridge) is simple: enumerate vertices
  D best=-1e9,bx=0,by=0;
  auto val=[&](D x,D y){D t=1e9;for(int i=0;i<m;i++){D z=c[i]+p[i]*x+q[i]*y;if(z<t){t=z;if(t<=best)return t;}}return t;};
  auto tr=[&](D x,D y){if(fabs(x)>r*(1+1e-9)||fabs(y)>r*(1+1e-9))return;D t=val(x,y);if(t>best){best=t;bx=x;by=y;}};
  tr(0,0);tr(r,r);tr(r,-r);tr(-r,r);tr(-r,-r);
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){D pp=p[i]-p[j],qq=q[i]-q[j],cc=c[j]-c[i]; // pp x+qq y=cc
    if(fabs(qq)>1e-14){tr(r,(cc-pp*r)/qq);tr(-r,(cc+pp*r)/qq);} if(fabs(pp)>1e-14){tr((cc-qq*r)/pp,r);tr((cc+qq*r)/pp,-r);}
    for(int k=j+1;k<m;k++){D p2=p[i]-p[k],q2=q[i]-q[k],c2=c[k]-c[i];D dt=pp*q2-qq*p2;if(fabs(dt)<1e-13)continue;tr((cc*q2-qq*c2)/dt,(pp*c2-cc*p2)/dt);}}
  D un[3],nn=0;for(int k=0;k<3;k++){un[k]=u[k]+bx*e1[k]+by*e2[k];nn+=un[k]*un[k];}nn=sqrt(nn);for(int k=0;k<3;k++)un[k]/=nn;
  // multipliers at (bx,by): active set
  D sn[64];int wn[64];D fn=fval(T,V,un,sn,wn);
  D gain=best-f;
  if(gain<1e-13||r<1e-10){ // multipliers here: convex comb of active gradients = 0 (min norm among pairs/triples)
   break;}
  if(fn>f+0.05*gain){memcpy(u,un,sizeof un);f=fn;memcpy(s,sn,sizeof sn);memcpy(w,wn,sizeof wn);D st=max(fabs(bx),fabs(by));if(st<r*.5)r=max(st*2,1e-12);if(gain<1e-13)break;}
  else r*=0.3;
 }
 // active set
 {D e1[3],e2[3];D a[3]={fabs(u[0])<.6?1.:0.,fabs(u[0])<.6?0.:1.,0};D d=a[0]*u[0]+a[1]*u[1]+a[2]*u[2];D n=0;for(int k=0;k<3;k++){e1[k]=a[k]-d*u[k];n+=e1[k]*e1[k];}n=sqrt(n);for(int k=0;k<3;k++)e1[k]/=n;
  e2[0]=u[1]*e1[2]-u[2]*e1[1];e2[1]=u[2]*e1[0]-u[0]*e1[2];e2[2]=u[0]*e1[1]-u[1]*e1[0];
  D p[64],q[64];int bb[64],rr[64];int m=0;
  for(int b=0;b<T;b++)if(s[b]-0.5<f+1e-7)for(int i=0;i<3;i++){const D*v=V+9*b+3*i;D x=v[0]*u[0]+v[1]*u[1]+v[2]*u[2];if(x*x-0.5<f-1e-7||i!=w[b])continue;
   if(m<20){p[m]=2*x*(v[0]*e1[0]+v[1]*e1[1]+v[2]*e1[2]);q[m]=2*x*(v[0]*e2[0]+v[1]*e2[1]+v[2]*e2[2]);bb[m]=b;rr[m]=i;m++;}}
  D bn=1e9;na=0;
  auto tryset=[&](int k,const int*ix,const D*l){D X=0,Y=0;for(int i=0;i<k;i++){if(l[i]<-1e-12)return;X+=l[i]*p[ix[i]];Y+=l[i]*q[ix[i]];}D nr=X*X+Y*Y;if(nr<bn-1e-14){bn=nr;na=k;for(int i=0;i<k;i++){ab[i]=bb[ix[i]];ar[i]=rr[ix[i]];al[i]=l[i];}}};
  for(int i=0;i<m;i++){D l=1;tryset(1,&i,&l);}
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){D dx=p[j]-p[i],dy=q[j]-q[i];D L=-(p[i]*dx+q[i]*dy)/(dx*dx+dy*dy+1e-300);if(L>0&&L<1){int ix[2]={i,j};D l[2]={1-L,L};tryset(2,ix,l);}}
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){D a11=p[j]-p[i],a12=p[k]-p[i],a21=q[j]-q[i],a22=q[k]-q[i];D dt=a11*a22-a12*a21;if(fabs(dt)<1e-12)continue;
   D x=(-p[i]*a22+q[i]*a12)/dt,y=(-a11*q[i]+a21*p[i])/dt;D l[3]={1-x-y,x,y};int ix[3]={i,j,k};tryset(3,ix,l);}
 }
 return f;}
// main: V[T][3][3]. mode bit0: grid, bit1: arrangement vertices. out arrays sized cap. thr: only seeds with f > fmax-thr
extern "C" int peaks(int T,const D*V,int mode,D margin,int cap,D*val,D*U,int*na,int*ab,int*ar,D*al){
 vector<pair<D,array<D,3>>> seeds;
 if(mode&1){vector<F> f;fgrid(T,V,f);F mx=-9;for(F x:f)mx=max(mx,x);mx-=.5f;
  for(int j=0;j<N;j++){if(f[j]-.5f<mx-margin)continue;bool ok=true;for(int k=0;k<K;k++)if(f[nb[j*K+k]]>f[j]){ok=false;break;}
   if(ok)seeds.push_back({f[j]-.5,{gx[j],gy[j],gz[j]}});}}
 if(mode&2){int R=3*T;for(int i=0;i<R;i++)for(int j=i+1;j<R;j++)for(int sg=-1;sg<=1;sg+=2){const D*v=V+3*i,*w=V+3*j;D c=0;for(int k=0;k<3;k++)c+=v[k]*w[k];c*=sg;
   if(1-c*c<1e-9)continue;D A=1/sqrt(2.)/(1+c);D pt[3];D h=1-A*A*(2+2*c);if(h<-1e-12)continue;h=sqrt(max(h,0.));D x[3]={v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0]};D nx=sqrt(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]);
   for(int s2=-1;s2<=1;s2+=2){for(int k=0;k<3;k++)pt[k]=A*(v[k]+sg*w[k])+s2*h*x[k]/nx;
    D f0=fval(T,V,pt,0,0);if(f0<-2e-3)continue;
    for(int q=0;q<12;q++){D an=q*M_PI/6+.1,rr=1e-3;D e1[3],e2[3];D a[3]={fabs(pt[0])<.6?1.:0.,fabs(pt[0])<.6?0.:1.,0};D d=a[0]*pt[0]+a[1]*pt[1]+a[2]*pt[2];D n=0;for(int k=0;k<3;k++){e1[k]=a[k]-d*pt[k];n+=e1[k]*e1[k];}n=sqrt(n);for(int k=0;k<3;k++)e1[k]/=n;
     e2[0]=pt[1]*e1[2]-pt[2]*e1[1];e2[1]=pt[2]*e1[0]-pt[0]*e1[2];e2[2]=pt[0]*e1[1]-pt[1]*e1[0];
     for(D r2:{1e-3,1e-5}){D z[3];D nz=0;for(int k=0;k<3;k++){z[k]=pt[k]+r2*(cos(an)*e1[k]+sin(an)*e2[k]);nz+=z[k]*z[k];}nz=sqrt(nz);for(int k=0;k<3;k++)z[k]/=nz;
      D ff=fval(T,V,z,0,0);if(ff>-1e-9)seeds.push_back({ff,{z[0],z[1],z[2]}});}}}}}
 sort(seeds.begin(),seeds.end(),[](auto&a,auto&b){return a.first>b.first;});
 int m=0;
 for(auto&s:seeds){if(m>=cap)break;D u[3]={s.second[0],s.second[1],s.second[2]};int n1,b1[3],r1[3];D l1[3];
  D v=ascend(T,V,u,n1,b1,r1,l1,0.02);bool dup=false;for(int i=0;i<m;i++){D c=u[0]*U[3*i]+u[1]*U[3*i+1]+u[2]*U[3*i+2];if(1-c*c<1e-10){dup=true;break;}}
  if(dup||n1==0)continue;val[m]=v;for(int k=0;k<3;k++)U[3*m+k]=u[k];na[m]=n1;for(int k=0;k<3;k++){ab[3*m+k]=k<n1?b1[k]:0;ar[3*m+k]=k<n1?r1[k]:0;al[3*m+k]=k<n1?l1[k]:0;}m++;}
 return m;}
