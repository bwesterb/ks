// evalcover: exact (up to rounding) evaluation of a set of bases as a cover.
// build: g++ -O3 -march=native -o evalcover evalcover.cpp
// usage: ./evalcover [-a] < sets.txt      one set per line: 9*T numbers = T bases of 3 rays of 3 coordinates (any length)
//        output per line: rays T maxmin uncovered_area% ux uy uz orth_error   (-a: skip the area)
//        python: from evalcover import evalcover; r = evalcover(B)   B of shape (T,3,3)
// maxmin = max over u of min over bases of max x_v(u), x=<u,v>^2.  COVER iff maxmin <= 1/2 (so 0.5 within 1e-12
// needs exact arithmetic: exactcover.py). Area is in % of the sphere, 0 for a cover.
//
// Why it is exact. Let u be a global maximum with value t>0; choose in each base a ray of largest x and the sign
// with <u,w>>0. Then u maximises locally the minimum of the linear functions <.,w> on the sphere, so u is the direction
// of the point of least norm of conv{w}, which lies on a face with 1, 2 or 3 independent vertices: u=v, u=v+-w, or
// <u,+-v>=<u,+-w>=<u,+-z>. All of these are tried. Every value printed is a value actually taken at the u printed.
// Area: the uncovered set is bounded by arcs of circles of radius 45 degrees round +-v, always on the inner side; Stokes.
#include <cstdio>
#include <cmath>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <iostream>
#include <sstream>
#include <algorithm>
struct V{double x,y,z;};
static inline double dt(const V&a,const V&b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static inline V cr(const V&a,const V&b){return{a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
static inline V sc(const V&a,double s){return{a.x*s,a.y*s,a.z*s};}
static inline V ad(const V&a,const V&b){return{a.x+b.x,a.y+b.y,a.z+b.z};}
static inline V nm(const V&a){return sc(a,1/std::sqrt(dt(a,a)));}
struct Cover{
  std::vector<V> r; std::vector<std::array<int,3>> b; double orth=0;
  Cover(const double*c,int T,double tol=1e-9){
    for(int i=0;i<T;i++){std::array<int,3> q;V w[3];
      for(int k=0;k<3;k++){w[k]=nm({c[9*i+3*k],c[9*i+3*k+1],c[9*i+3*k+2]});int j=0;
        for(;j<(int)r.size();j++){V d=cr(r[j],w[k]);if(dt(d,d)<tol*tol)break;}
        if(j==(int)r.size())r.push_back(w[k]); q[k]=j;}
      for(int k=0;k<3;k++)orth=std::max(orth,std::fabs(dt(w[k],w[(k+1)%3])));
      b.push_back(q);}
  }
  double f(const V&u,double cut,int&hint)const{ // min over bases of max x; stops when <=cut
    double m=2; int T=b.size();
    for(int h=-1;h<T;h++){const auto&q=b[h<0?hint:h];double s=0;
      for(int k=0;k<3;k++){double d=dt(u,r[q[k]]);d*=d;if(d>s)s=d;}
      if(s<m){m=s;if(m<=cut){hint=h<0?hint:h;return m;}}}
    return m;}
  double maxmin(V&best)const{
    double B=0;int h=0,n=r.size();best={0,0,1};
    auto tr=[&](const V&u){double x=f(u,B,h);if(x>B){B=x;best=u;}};
    for(int i=0;i<n;i++)tr(r[i]);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int s=-1;s<2;s+=2)tr(nm(ad(r[i],sc(r[j],s))));
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){V c3=cr(r[i],r[j]);
      for(int k=0;k<j;k++){double D=dt(c3,r[k]);if(std::fabs(D)<1e-13)continue;
        V c1=cr(r[j],r[k]),c2=cr(r[k],r[i]);
        for(int s=0;s<4;s++){V w=ad(ad(c1,sc(c2,s&1?-1:1)),sc(c3,s&2?-1:1));double N=dt(w,w);
          if(D*D<(B-1e-11)*N)continue; tr(sc(w,1/std::sqrt(N)));}}}
    return B;}
  static double tri(const V&a,const V&b,const V&c){return 2*std::atan2(dt(a,cr(b,c)),1+dt(a,b)+dt(b,c)+dt(c,a));}
  // g (optional, n vectors) receives d(area fraction)/d(ray): on an arc round c the boundary moves outward by <delta,w>/... , ds=sin45 dt
  double area(V*G=0)const{ // fraction of the sphere
    const double P=M_PI,h=std::sqrt(.5);int n=r.size();double S=0;V N=nm({.3217,-.5713,.7541});
    std::vector<double> a;
    for(int i=0;i<n;i++)for(int sg=-1;sg<2;sg+=2){
      V c=sc(r[i],sg),e=nm(cr(c,std::fabs(c.x)<.6?V{1,0,0}:V{0,1,0})),g=cr(c,e);a.clear();
      for(int k=0;k<4;k++)a.push_back(.1234567+k*P/2);
      auto pt=[&](double t){return sc(ad(c,ad(sc(e,std::cos(t)),sc(g,std::sin(t)))),h);};
      for(int j=0;j<n;j++)if(j!=i)for(int s=-1;s<2;s+=2){ // h*(c.w + A cos(t-p)) = h
        V w=sc(r[j],s);double x=dt(e,w),y=dt(g,w),A=std::hypot(x,y),q=(1-dt(c,w))/A;
        if(q>1-1e-12)continue; // disjoint or tangent
        double p=std::atan2(y,x),d=std::acos(q);
        for(int z=-1;z<2;z+=2){double t=std::fmod(p+z*d+4*P,2*P);a.push_back(t);}}
      std::sort(a.begin(),a.end());a.push_back(a[0]+2*P);
      for(size_t k=0;k+1<a.size();k++){double L=a[k+1]-a[k];if(L<1e-12)continue;
        V m=pt(a[k]+.4142*L);bool in=true;
        for(auto&q:b){if(q[0]==i||q[1]==i||q[2]==i)continue;bool o=false;
          for(int l=0;l<3;l++){double d=dt(m,r[q[l]]);if(d*d>.5)o=true;}
          if(!o){in=false;break;}}
        if(!in)continue;V p1=pt(a[k]),p2=pt(a[k+1]);
        if(G){double q=h/(4*P)*sg;double A=std::sin(a[k+1])-std::sin(a[k]),B=std::cos(a[k])-std::cos(a[k+1]);G[i]=ad(G[i],sc(ad(sc(e,A),sc(g,B)),q));}
        S+=tri(N,p1,p2)+L*(1-h)-tri(c,p1,p2);}}
    S=std::fmod(S,4*P);if(S<-1e-7)S+=4*P;if(S>4*P-1e-6)S=0;return std::fabs(S)/(4*P);}
};
extern "C" void evalcover_c(const double*c,int T,int doarea,double*out){Cover C(c,T);V u;
  out[0]=C.r.size();out[1]=T;out[2]=C.maxmin(u);out[3]=doarea?100*C.area():-1;out[4]=u.x;out[5]=u.y;out[6]=u.z;out[7]=C.orth;}
// rays V (n,3) unit, bases as index triples: area fraction and its gradient (no merging of rays)
extern "C" double evalarea_c(const double*c,int n,const int*b,int T,double*g){Cover C(c,0);for(int i=0;i<n;i++)C.r.push_back({c[3*i],c[3*i+1],c[3*i+2]});
  for(int i=0;i<T;i++)C.b.push_back({b[3*i],b[3*i+1],b[3*i+2]});std::vector<V> G(n,V{0,0,0});double a=C.area(G.data());memcpy(g,G.data(),24*n);return a;}
#ifndef EVALCOVER_NO_MAIN
int main(int n,char**v){bool ar=!(n>1&&!strcmp(v[1],"-a"));std::string l;
  while(std::getline(std::cin,l)){std::vector<double> c;const char*p=l.c_str();char*e;
    for(;;){double x=strtod(p,&e);if(e==p)break;c.push_back(x);p=e;}
    if(c.empty())continue;if(c.size()%9){puts("bad line: not a multiple of 9 numbers");continue;}
    double o[8];evalcover_c(c.data(),c.size()/9,ar,o);
    printf("%d %d %.15f %.10f %.12f %.12f %.12f %.1e\n",(int)o[0],(int)o[1],o[2],o[3],o[4],o[5],o[6],o[7]);}
}
#endif
