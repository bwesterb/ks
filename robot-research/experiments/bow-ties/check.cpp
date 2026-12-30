// CERTU checker for ONE box of s.  Shares no code with game.cpp.  Everything rests on PROOF.md, sections 2 to 5 (here: README.md).
// usage: check n1 n2 m1 m2 ec  slo shi (degrees, as integers over 1000)  Nu Nlon  file
// file (written by gather.py): lines   level g_1..g_ec  k  then k rows  weight angles(n1,n2,m1,m2 in units of 180/576; ec in units of 180/(12*2^(level+2)))
// prints for each line the recomputed bound (share of the sphere, rounded up) ; the caller compares with the claim and checks that the boxes cover everything
#include <iostream>
#include <fstream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <map>
#include <cstdint>
#include <bit>
#include <queue>
#include <array>
typedef std::vector<uint64_t> Set; static const double DEG=M_PI/180, PAD=1e-9;
struct V{double x,y,z;}; static double lineangle(const V&p,const V&q){ double c=std::fabs(p.x*q.x+p.y*q.y+p.z*q.z); return std::acos(std::min(1.0,c)); }
static size_t words,cells; static std::vector<V> P; static std::vector<double> rad,spin;
static void orin(Set&a,const Set&b){ for(size_t w=0;w<words;w++)a[w]|=b[w]; }
// family of refusal sets of one ray: fine sets for angle boxes, coarser ones are unions of four
struct Family{ int n; std::vector<std::vector<Set>> lev; /* lev[0] coarsest */
  void build(std::vector<Set>&&fine,int steps){ lev.assign(steps+1,{}); lev[steps]=std::move(fine); for(int l=steps;l>0;l--){ size_t m=lev[l].size()/4; lev[l-1].assign(m,Set(words,0)); for(size_t k=0;k<4*m;k++)orin(lev[l-1][k/4],lev[l][k]); } } };
static long measure(const Family&f,int l,const std::vector<int>&i,const uint64_t*R){ const uint64_t*a=f.lev[l][i[0]].data(),*b=f.lev[l][i[1]].data(); long s=0; if(f.n==2){ for(size_t w=0;w<words;w++)s+=std::popcount((a[w]|b[w])&R[w]); } else { const uint64_t*c=f.lev[l][i[2]].data(); for(size_t w=0;w<words;w++)s+=std::popcount((a[w]|b[w]|c[w])&R[w]); } return s; }
struct Item{ long v; int l; std::vector<int> i; bool operator<(const Item&o)const{ return v<o.v; } };
// largest measure of R cut with a union of n fine sets: best first; the first fine item that comes out is the largest
static long largest(const Family&f,const Set&R,const std::vector<std::pair<int,int>>&range){ std::priority_queue<Item> q; std::vector<int> i(f.n); 
  auto start=[&](auto&&self,int k)->void{ if(k==f.n){ q.push({measure(f,0,i,R.data()),0,i}); return; } for(int g=range[k].first;g<range[k].second;g++){ if(k&&g<i[k-1]&&range[k]==range[k-1])continue; i[k]=g; self(self,k+1);} }; start(start,0);
  int top=(int)f.lev.size()-1; while(true){ Item t=q.top(); q.pop(); if(t.l==top)return t.v; int nch=1; for(int k=0;k<f.n;k++)nch*=4; for(int c=0;c<nch;c++){ std::vector<int> j(f.n); int r=c; bool skip=false; for(int k=0;k<f.n;k++){j[k]=4*t.i[k]+r%4; r/=4; if(k&&t.i[k]==t.i[k-1]&&j[k]<j[k-1])skip=true;} if(!skip)q.push({measure(f,t.l+1,j,R.data()),t.l+1,j}); } } }
int main(int argc,char**argv){ int cnt[5]; for(int k=0;k<5;k++)cnt[k]=std::atoi(argv[1+k]); double slo=std::atoi(argv[6])/1000.0*DEG, shi=std::atoi(argv[7])/1000.0*DEG; int Nu=std::atoi(argv[8]),Nl=std::atoi(argv[9]); std::ifstream in(argv[10]);
  double mid=(slo+shi)/2, turn=(shi-slo)/4+1e-12;   // each frame turns by at most (shi-slo)/4 from its middle position
  double dir[4]={-mid/2,-mid/2+M_PI/2,mid/2,mid/2+M_PI/2}; V arm[4],e3{0,0,1}; for(int k=0;k<4;k++)arm[k]={std::cos(dir[k]),std::sin(dir[k]),0};
  std::vector<std::array<double,5>> ang; std::vector<char> in1,in2;
  for(int a=0;a<Nu;a++){ double u0=(double)a/Nu,u1=(double)(a+1)/Nu,uc=(u0+u1)/2,lc=std::asin(uc); double dlat=std::max(std::asin(u1)-lc,lc-std::asin(u0)); double rho=std::sqrt(dlat*dlat+(1-u0*u0)*(M_PI/Nl)*(M_PI/Nl))+PAD, r=std::sqrt(1-uc*uc);
    for(int b=0;b<Nl;b++){ double lo=2*M_PI*(b+0.5)/Nl; V p{uc,r*std::cos(lo),r*std::sin(lo)}; double A[5]; for(int k=0;k<4;k++)A[k]=lineangle(p,arm[k]); A[4]=lineangle(p,e3); double tr=turn*std::min(1.0,std::sin(A[4])+rho); double lim=M_PI/4-rho-tr-PAD; if(A[4]<=M_PI/4-rho-PAD)continue; bool g=A[0]>lim&&A[1]>lim,h=A[2]>lim&&A[3]>lim; if(!g&&!h)continue; P.push_back(p); rad.push_back(rho); spin.push_back(tr); in1.push_back(g); in2.push_back(h); ang.push_back({A[0],A[1],A[2],A[3],A[4]}); } }
  cells=P.size(); words=(cells+511)/512*8; // refusal(ray, f1, f2, al, half): cells in which the ray may have larger angle than some line cos t f1 + sin t f2, |t - al| <= half
  // largest |<p, line>| over the box: the box is shorter than 90 degrees, so either an end or, if the derivative changes sign inside, the length of the projection
  auto refusal=[&](int ray,const V&f1,const V&f2,double al,double half){ Set s(words,0); double c0=std::cos(al-half),s0=std::sin(al-half),c1=std::cos(al+half),s1=std::sin(al+half);
    for(size_t c=0;c<cells;c++){ const V&p=P[c]; double a=p.x*f1.x+p.y*f1.y+p.z*f1.z,b=p.x*f2.x+p.y*f2.y+p.z*f2.z, v0=a*c0+b*s0,v1=a*c1+b*s1,d0=b*c0-a*s0,d1=b*c1-a*s1; double m=std::max(std::fabs(v0),std::fabs(v1)); if(d0*v0>=0&&d1*v1<=0) m=std::max(m,std::hypot(a,b));
      if(std::acos(std::min(1.0,m))<ang[c][ray]+2*rad[c]+(ray<4?2*spin[c]:0)+3*PAD) s[c/64]|=1ull<<(c%64); } return s; };
  Family F[4]; const int K=576; for(int r=0;r<4;r++){ int mate=r^1; std::vector<Set> fine; for(int k=0;k<K;k++){ double sg=(r&1)?-1:1; fine.push_back(refusal(r,V{sg*arm[mate].x,sg*arm[mate].y,0},e3,(k+0.5)*M_PI/K,M_PI/K/2)); } F[r].n=cnt[r]; F[r].build(std::move(fine),3); }   // 9, 36, 144, 576 sets
  std::map<int,Family> centre; // per level: 12*2^level boxes, each cut in 4
  Set gap1(words,0),gap2(words,0); for(size_t c=0;c<cells;c++){ if(in1[c])gap1[c/64]|=1ull<<(c%64); if(in2[c])gap2[c/64]|=1ull<<(c%64); }
  int level; long nlines=0; while(in>>level){ std::vector<int> g(cnt[4]); for(int&x:g)in>>x; int k; in>>k; if(!centre.count(level)){ int m=12<<(level+2); std::vector<Set> fine; for(int q=0;q<m;q++){ fine.push_back(refusal(4,V{1,0,0},V{0,1,0},(q+0.5)*M_PI/m,M_PI/m/2)); } centre[level].n=cnt[4]; centre[level].build(std::move(fine),1); }
    Family&Z=centre[level]; Set M(words,0); for(int x:g)orin(M,Z.lev[0][x]); std::vector<std::vector<float>> freq(5,std::vector<float>(cells,0)); float tot=0;
    for(int q=0;q<k;q++){ int w; in>>w; tot+=w; for(int r=0;r<5;r++){ Set u(words,0); for(int j=0;j<cnt[r];j++){int x; in>>x; orin(u,r<4?F[r].lev[3].at(x):Z.lev[1].at(x));} float*f=freq[r].data(); for(size_t c=0;c<cells;c++)f[c]+=(float)w*(float)(u[c/64]>>(c%64)&1); } }
    // labels: any choice is allowed; the cheapest against the listed mixture is taken
    long bound=0; Set R[5]; for(auto&s:R)s.assign(words,0); for(size_t c=0;c<cells;c++){ uint64_t bit=1ull<<(c%64); if(!(M[c/64]&bit))continue; int x=0,y=2; if(k){ x=freq[1][c]<freq[0][c]?1:0; y=freq[3][c]<freq[2][c]?3:2; } else { x=ang[c][1]<ang[c][0]?1:0; y=ang[c][3]<ang[c][2]?3:2; }
      float both=(in1[c]?freq[x][c]:0)+(in2[c]?freq[y][c]:0); if(!k||(both<=tot&&both<=freq[4][c])){ if(in1[c])R[x][c/64]|=bit; if(in2[c])R[y][c/64]|=bit; } else if(freq[4][c]<tot)R[4][c/64]|=bit; else bound++; }
    std::vector<std::pair<int,int>> all; for(int r=0;r<4;r++){ all.assign(cnt[r],{0,9}); bound+=largest(F[r],R[r],all); } std::vector<std::pair<int,int>> box; for(int x:g)box.push_back({x,x+1}); bound+=largest(Z,R[4],box);
    std::cout<<level; for(int x:g)std::cout<<' '<<x; std::cout<<' '<<bound<<'\n'; nlines++; }
  std::cout<<"END "<<nlines<<" boxes "<<cells<<" cells unit "<<(long)Nu*Nl<<std::endl; }
