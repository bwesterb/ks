// Two parts:  FE  a quick test of a table with floating point (signs(), logs());  CE  exact certificates in whole numbers for the Lean checker (Check.lean).
// A table t is n x n: t[i][j] = slot (0-2) of base i in its contact with base j, 3 = no contact, -1 = not known yet.  Ray a of base i has the number 3i+a.
// The result depends only on the table: no clock, fixed seeds, own shuffle.
#pragma once
#include <bits/stdc++.h>
typedef std::vector<int> VI; typedef std::vector<VI> Tab;

// ---------- quick test: signs (linear equations mod 2, no case splits) and logarithms (equations with two terms, then a linear program)
struct FE{ static constexpr int W=6; struct B{uint64_t w[W];}; // bit 383 = constant
  struct Eq{short n;short t[4][5];/*vars*/signed char c[4],s[4];int id;}; 
  Eq eq[4000];int ne,nv;int num[352];signed char stt[27][27];B rep[352];int rot[27],Id[27][27];
  std::vector<int> two;
  int bsx[9][9];FE(){for(int x=0;x<27;x++){rot[x]=x/3*3+(x%3+1)%3;for(int y=0;y<27;y++)Id[x][y]=x<y?y*(y-1)/2+x:x*(x-1)/2+y;}}
  const Tab*TT;void build(const Tab&t){TT=&t;int n=t.size();ne=nv=0;memset(num,-1,sizeof num);two.clear();
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){int p=t[i][j],q=t[j][i];for(int a=0;a<3;a++)for(int b=0;b<3;b++){int s;if(p==3||(p>=0&&p!=a)||(q>=0&&q!=b))s=1;else if(p>=0&&q>=0)s=0;else s=-1;stt[3*i+a][3*j+b]=s;}}
    auto v=[&](int x,int y){int d=Id[x][y];if(num[d]<0)num[d]=nv++;return num[d];};
    // products G x z G z y for z of base j
    for(int x=0;x<3*n;x++)for(int y=x+1;y<3*n;y++){int bx=x/3,by=y/3;
      if(bx!=by&&stt[x][y]==-1)goto minor;
      for(int j=0;j<n;j++)if(j!=bx&&j!=by){Eq&e=eq[ne];e.n=0;bool u=false;for(int c=0;c<3&&!u;c++){int z=3*j+c;int a=stt[x][z],b=stt[z][y];if(!a||!b)continue;if(a<0||b<0){u=true;break;}e.t[e.n][0]=x*27+z;e.t[e.n][1]=z*27+y;e.c[e.n]=2;e.s[e.n]=0;e.n++;}if(u)continue;if(bx!=by&&stt[x][y]==1){e.t[e.n][0]=x*27+y;e.c[e.n]=1;e.s[e.n]=1;e.n++;}if(e.n<2)continue;e.id=(x*27+y)*10+j;fin(e,v);}
      minor: if(bx!=by){Eq&e=eq[ne];e.n=0;int a=rot[x],b=rot[a],c=rot[y],d=rot[c];int q[2][4]={{a,c,b,d},{a,d,b,c}};bool u=false;for(int k=0;k<2&&!u;k++){int s1=stt[q[k][0]][q[k][1]],s2=stt[q[k][2]][q[k][3]];if(!s1||!s2)continue;if(s1<0||s2<0){u=true;break;}e.t[e.n][0]=q[k][0]*27+q[k][1];e.t[e.n][1]=q[k][2]*27+q[k][3];e.c[e.n]=2;e.s[e.n]=k;e.n++;}if(!u){if(stt[x][y]<0)u=true;else if(stt[x][y]==1){e.t[e.n][0]=x*27+y;e.c[e.n]=1;e.s[e.n]=1;e.n++;}}if(!u&&e.n>=2){e.id=(x*27+y)*10+9;fin(e,v);}}
    } }
  template<class F>void fin(Eq&e,F&v){for(int k=0;k<e.n;k++)for(int l=0;l<e.c[k];l++)e.t[k][l]=v(e.t[k][l]/27,e.t[k][l]%27);if(e.n==2)two.push_back(ne);ne++;}
  static void X(B&a,const B&b){for(int i=0;i<W;i++)a.w[i]^=b.w[i];}
  bool addx(B b){int l=-1;for(int i=0;i<W;i++){uint64_t w=b.w[i];if(i==W-1)w&=~(1ull<<63);if(w){l=64*i+__builtin_ctzll(w);break;}}if(l<0)return b.w[W-1]!=0;/*conflict if constant*/int q=l>>6;uint64_t m=1ull<<(l&63);for(int v=0;v<nv;v++)if(rep[v].w[q]&m)X(rep[v],b);return false;}
  B val(const Eq&e,int k){B b=rep[e.t[k][0]];for(int l=1;l<e.c[k];l++)X(b,rep[e.t[k][l]]);if(e.s[k])b.w[W-1]^=1ull<<63;return b;}
  // true: the signs are impossible
  bool signs(){for(int v=0;v<nv;v++){memset(&rep[v],0,sizeof(B));rep[v].w[v>>6]|=1ull<<(v&63);}
    for(int i:two){B a=val(eq[i],0);X(a,val(eq[i],1));a.w[W-1]^=1ull<<63;if(addx(a))return true;}
    static std::vector<char> done;done.assign(ne,0);bool ch=true;while(ch){ch=false;for(int i=0;i<ne;i++)if(eq[i].n>2&&!done[i]){Eq&e=eq[i];B r[4];r[0]=val(e,0);int cls[4]={0,0,0,0},nc=1,fi[4]={0};bool opp=false;for(int k=1;k<e.n&&!opp;k++){r[k]=val(e,k);int c=0;for(;c<nc;c++){B d=r[k];X(d,r[fi[c]]);bool co=d.w[W-1]>>63;d.w[W-1]&=~(1ull<<63);bool z=true;for(int q=0;q<W;q++)if(d.w[q])z=false;if(z){if(co)opp=true;break;}}if(c==nc){fi[nc]=k;nc++;}cls[k]=c;}
        if(opp){done[i]=1;continue;}if(nc==1)return true;if(nc==2){B b=r[0];X(b,r[fi[1]]);b.w[W-1]^=1ull<<63;done[i]=1;if(addx(b))return true;ch=true;}}}
    return false;}
  // true: the logarithms are impossible; then sup, supw = parameters and weights of a positive combination that is 0
  std::vector<float> Q;VI sup;std::vector<double> supw;
  bool logs(){if(two.empty())return false;int D=0,n=TT->size();int(&bs)[9][9]=bsx;const Tab&t=*TT;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if(t[i][j]==3){bs[i][j]=D;D+=9;}else if(t[i][j]>=0&&t[j][i]>=0){bs[i][j]=D;D+=4;}else bs[i][j]=-1;}
    // rows: entries, then the parameters
    static int pa[352][2];auto rk=[](int p,int u){return u<p?u:u-1;};
    for(int x=0;x<3*n;x++)for(int y=x+1;y<3*n;y++){int d=num[Id[x][y]];if(d<0||x/3==y/3)continue;int i=x/3,j=y/3,u=x%3,w=y%3,b=bs[i][j];if(b<0)return false;pa[d][1]=-1;if(t[i][j]==3)pa[d][0]=b+3*u+w;else{int P=t[i][j],q=t[j][i];if(w==q)pa[d][0]=b+rk(P,u);else if(u==P)pa[d][0]=b+2+rk(q,w);else{pa[d][0]=b+1-rk(P,u);pa[d][1]=b+3-rk(q,w);}}}
    Q.assign((size_t)D*D,0);for(int k=0;k<D;k++)Q[(size_t)k*D+k]=1;static std::unordered_set<uint64_t> hs;hs.clear();static uint64_t rz[400];if(!rz[0]){std::mt19937_64 g(5);for(auto&z:rz)z=g()|1;}
    std::vector<char>isp(D);std::vector<float> r(D);
    for(int i:two){Eq&e=eq[i];if(e.id%10==9)continue;uint64_t h=0;for(int k=0;k<2;k++)for(int l=0;l<e.c[k];l++)for(int o=0;o<2;o++){int z=pa[e.t[k][l]][o];if(z>=0)h+=k?-rz[z]:rz[z];}if(!h||hs.count(h)||hs.count(-h))continue;hs.insert(h);
      std::fill(r.begin(),r.end(),0.f);for(int k=0;k<2;k++)for(int l=0;l<e.c[k];l++)for(int o=0;o<2;o++){int y=pa[e.t[k][l]][o];if(y<0)continue;const float*p=&Q[(size_t)y*D];float*rr=r.data();if(k)for(int z=0;z<D;z++)rr[z]-=p[z];else for(int z=0;z<D;z++)rr[z]+=p[z];}
      int c=-1;float bb=1e-3;for(int z=0;z<D;z++)if(std::fabs(r[z])>bb){bb=std::fabs(r[z]);c=z;}if(c<0)continue;float d=1/r[c];for(int z=0;z<D;z++){r[z]*=d;if(std::fabs(r[z])<1e-5f)r[z]=0;}isp[c]=1;
      for(int v=0;v<D;v++){float*p=&Q[(size_t)v*D];float f=p[c];if(f!=0){bool pos=false;for(int z=0;z<D;z++){p[z]-=f*r[z];if(std::fabs(p[z])<1e-5f)p[z]=0;if(p[z]>0)pos=true;}p[c]=0;if(!pos){sup.assign(1,v);supw.assign(1,1.);for(int z=0;z<D;z++)if(p[z]<0){sup.push_back(z);supw.push_back(-p[z]);}return true;}}}}
    VI fr;for(int c=0;c<D;c++)if(!isp[c])fr.push_back(c);int K=fr.size();
    // unique nontrivial rows (free variables: unit vectors)
    VI own;std::vector<std::vector<double>> A;std::set<std::vector<double>> seen;for(int v=0;v<D;v++){std::vector<double> a(K);double m=0;for(int k=0;k<K;k++){a[k]=Q[(size_t)v*D+fr[k]];m=std::max(m,std::fabs(a[k]));}for(double&z:a)z/=m;std::vector<double> rr=a;for(double&z:rr)z=std::round(z*1e4);if(seen.insert(rr).second){A.push_back(a);own.push_back(v);}}
    int M=A.size(),R=K+1;bool neg=false;for(auto&a:A)for(double z:a)if(z<0)neg=true;if(!neg)return false;
    std::vector<double> T((size_t)R*(M+1));auto t_=[&](int k,int i)->double&{return T[(size_t)k*(M+1)+i];};VI bas(R,-1);for(int k=0;k<K;k++){for(int i=0;i<M;i++)t_(k,i)=A[i][k];t_(k,M)=1e-7*(1+(k*7919%1000)/1000.);}for(int i=0;i<=M;i++)t_(K,i)=1;
    std::vector<double>ob(M+1);for(int k=0;k<R;k++)for(int i=0;i<=M;i++)ob[i]+=t_(k,i);int it=0;
    while(true){if(ob[M]<2e-5){sup.clear();supw.clear();for(int k=0;k<R;k++)if(bas[k]>=0&&T[(size_t)k*(M+1)+M]>2e-5)sup.push_back(own[bas[k]]);return true;}int e=-1;double be=1e-8;for(int i=0;i<M;i++)if(ob[i]>be){be=ob[i];e=i;if(it>400)break;}if(e<0)return false;int q=-1;double br=1e300;for(int k=0;k<R;k++)if(t_(k,e)>1e-8){double z=t_(k,M)/t_(k,e);if(z<br){br=z;q=k;}}if(q<0)return false;
      double d=1/t_(q,e);for(int i=0;i<=M;i++)t_(q,i)*=d;for(int k=0;k<R;k++)if(k!=q&&t_(k,e)!=0){double f=t_(k,e);double*a=&t_(k,0),*b=&t_(q,0);for(int i=0;i<=M;i++)a[i]-=f*b[i];}
      double f=ob[e];if(bas[q]<0){/* leaving artificial: its column drops out */} {double*b=&t_(q,0);for(int i=0;i<=M;i++)ob[i]-=f*b[i];}bas[q]=e;if(it%20==19){std::fill(ob.begin(),ob.end(),0);for(int k=0;k<R;k++)if(bas[k]<0)for(int i=0;i<=M;i++)ob[i]+=t_(k,i);}if(++it>3000)return false;}
  }
};
// ---------- exact certificates
template<class V>void mix(V&v,std::mt19937&g){for(size_t i=v.size();i>1;i--)std::swap(v[i-1],v[g()%i]);}
struct Big{ std::vector<uint32_t> w;size_t pos=0; // little endian bit stream
  void put(uint64_t v,int b){for(int i=0;i<b;i++){if(pos/32>=w.size())w.push_back(0);if(v>>i&1)w[pos/32]|=1u<<(pos%32);pos++;}}
  std::string hex()const{std::string s;char buf[12];int k=(int)w.size()-1;while(k>0&&!w[k])k--;if(k<0)return "0";snprintf(buf,12,"%x",w[k]);s=buf;for(k--;k>=0;k--){snprintf(buf,12,"%08x",w[k]);s+=buf;}return "0x"+s;}};
struct CE{ VI mp;int me(int e)const{int j=e%16,y=e/16%32,x=e/512;auto r=[&](int z){return 3*mp[z/3]+z%3;};return (j==9?9:mp[j])+16*(r(y)+32*r(x));}int mr(int z)const{return 3*mp[z/3]+z%3;} static const int NF=1024;typedef std::bitset<730> M;typedef std::bitset<NF> Pv;
  struct Q{int e;std::vector<std::pair<int,VI>> t;};
  int n;const Tab*T;std::vector<Q> qs;std::mt19937 rg{7};long nX=0,nE=0,sX=0,sE=0,mxS=0;
  static int rot(int x){return x/3*3+(x%3+1)%3;}
  static int id(int x,int y){return x<y?27*x+y:27*y+x;}
  int en(int x,int y){int i=x/3,j=y/3;if(i==j)return 0;int p=(*T)[i][j],q=(*T)[j][i];if(p==3||(p>=0&&p!=x%3)||(q>=0&&q!=y%3))return 1;if(p>=0&&q>=0)return 0;return 2;}
  bool mk(int x,int y,int j,Q&q){q.e=j+16*(y+32*x);q.t.clear();bool bad=false;auto pr=[&](int a,int b,int c,int d,int s){int u=en(a,b),v=en(c,d);if(!u||!v)return;if(u==2||v==2){bad=true;return;}q.t.push_back({s,{id(a,b),id(c,d)}});};
    if(j==9){int a=rot(x),b=rot(a),c=rot(y),d=rot(c);pr(a,c,b,d,0);pr(a,d,b,c,1);}else for(int c=0;c<3;c++)pr(x,3*j+c,3*j+c,y,0);
    int u=en(x,y);if(u==2)bad=true;if(u==1)q.t.push_back({1,{id(x,y)}});return !bad&&q.t.size()>=2;}
  void build(const Tab&t){rg.seed(7);T=&t;n=t.size();qs.clear();Q q;for(int x=0;x<3*n;x++)for(int y=x+1;y<3*n;y++){for(int j=0;j<n;j++)if(j!=x/3&&j!=y/3&&mk(x,y,j,q))qs.push_back(q);if(x/3!=y/3&&mk(x,y,9,q))qs.push_back(q);}}
  static M mask(const std::pair<int,VI>&t){M m;if(t.first)m.flip(0);for(int d:t.second)m.flip(d+1);return m;}
  struct St{int q,cls;std::vector<int> k1,k2;};
  // signs: one run over the equations with the indices I, in this order
  bool run(const VI&I,std::vector<St>&out,VI&fin){ std::vector<M> row;std::vector<int> pv;std::vector<Pv> pr;std::vector<St> f;
    auto red=[&](M m,Pv&p){for(size_t k=0;k<row.size();k++)if(m[pv[k]]){m^=row[k];p^=pr[k];}return m;};
    auto lst=[](const Pv&p){VI r;for(int i=p._Find_first();i<NF;i=p._Find_next(i))r.push_back(i);return r;};
    bool conf=false;Pv cp;
    auto add=[&](M m,St s){Pv p;M r=red(m,p);if(r.none())return false;if((int)f.size()>=NF)return false;p.flip(f.size());f.push_back(s);M r2=r;r2[0]=0;if(r2.none()){conf=true;cp=p;return true;}row.push_back(r);int b=r2._Find_first();pv.push_back(b);pr.push_back(p);return true;};
    for(int i:I)if(!conf&&qs[i].t.size()==2)add(mask(qs[i].t[0])^mask(qs[i].t[1])^M(1),{i,0,{},{}});
    std::vector<char> done(I.size());bool ch=true;while(ch&&!conf){ch=false;for(size_t z=0;z<I.size()&&!conf;z++)if(!done[z]&&qs[I[z]].t.size()>2){auto&t=qs[I[z]].t;int c=t.size();M r[4];Pv p[4];for(int k=0;k<c;k++)r[k]=red(mask(t[k]),p[k]);
        int cl[4];bool opp=false;VI rep;for(int k=0;k<c;k++){size_t q=0;for(;q<rep.size();q++){M d=r[k]^r[rep[q]];if(d.none())break;d[0]=0;if(d.none())opp=true;}cl[k]=q;if(q==rep.size())rep.push_back(k);}
        if(opp&&rep.size()>2){done[z]=1;continue;}if(rep.size()>2)continue;if(opp&&rep.size()==2){done[z]=1;continue;}
        St s{I[z],0,{},{}};
        if(rep.size()==1){cl[c-1]=1;}
        int cnt=0;for(int k=0;k<c;k++)cnt+=cl[k];
        if(c==3){int o=-1;for(int k=0;k<3;k++){int same=0;for(int l=0;l<3;l++)same+=cl[l]==cl[k];if(same==1)o=k;}int a=(o==0)?1:0,b=(o==2)?1:2;s.cls=o;s.k1=lst(p[a]^p[b]);M m=mask(t[o])^mask(t[a])^M(1);done[z]=1;if(add(m,s))ch=true;}
        else if(cnt==2){int o=0;for(int k=1;k<4;k++)if(cl[k]==cl[0])o=k;int a=o==1?2:1,b=o==3?2:3;s.cls=3+o;s.k1=lst(p[0]^p[o]);s.k2=lst(p[a]^p[b]);done[z]=1;if(add(mask(t[0])^mask(t[a])^M(1),s))ch=true;}
        else{int o=-1;for(int k=0;k<4;k++){int same=0;for(int l=0;l<4;l++)same+=cl[l]==cl[k];if(same==1)o=k;}VI w;for(int k=0;k<4;k++)if(k!=o)w.push_back(k);s.cls=o;s.k1=lst(p[w[0]]^p[w[1]]);s.k2=lst(p[w[0]]^p[w[2]]);done[z]=1;if(add(mask(t[o])^mask(t[w[0]])^M(1),s))ch=true;}
      }}
    if(!conf)return false;
    std::vector<char> need(f.size());fin=lst(cp);for(int k:fin)need[k]=1;for(int k=(int)f.size()-1;k>=0;k--)if(need[k]){for(int l:f[k].k1)need[l]=1;for(int l:f[k].k2)need[l]=1;}
    VI nw(f.size(),-1);out.clear();for(size_t k=0;k<f.size();k++)if(need[k]){nw[k]=out.size();St s=f[k];for(int&l:s.k1)l=nw[l];for(int&l:s.k2)l=nw[l];out.push_back(s);}for(int&k:fin)k=nw[k];return true;}
  // a short certificate of signs, written to o
  bool X(Big&o,int tries){VI I(qs.size());std::iota(I.begin(),I.end(),0);std::vector<St> b,c;VI fb,fc;if(!run(I,b,fb))return false;
    auto shr=[&](std::vector<St>&b,VI&fb){for(int r=0;r<3;r++){VI J;for(auto&s:b)J.push_back(s.q);mix(J,rg);if(run(J,c,fc)&&c.size()<=b.size()){b=c;fb=fc;}}
      std::set<int> kept;while(true){int z=-1;for(auto&s:b)if(!kept.count(s.q)){z=s.q;break;}if(z<0)break;VI J;for(auto&s:b)if(s.q!=z)J.push_back(s.q);if(run(J,c,fc)){b=c;fb=fc;}else kept.insert(z);}};
    shr(b,fb);for(int r=0;r<tries;r++){VI J=I;mix(J,rg);if(r%2){std::set<int> u;for(auto&s:b)u.insert(s.q);std::stable_partition(J.begin(),J.end(),[&](int q){return u.count(q)>0&&rg()%4;});}std::vector<St> d;VI fd;if(run(J,d,fd)){shr(d,fd);if(d.size()<b.size()){b=d;fb=fd;}}}
    int N=b.size();if(N>255)return false;nX++;sX+=N;mxS=std::max(mxS,(long)N);o.put(0,2);o.put(N,8);auto pc=[&](const VI&k,int s){std::vector<char> v(N);for(int l:k)v[s-1-l]=1;for(int i=0;i<N;i++)o.put(v[i],1);};pc(fb,N);for(int s=0;s<N;s++){o.put(me(qs[b[s].q].e),14);if(qs[b[s].q].t.size()>2){o.put(b[s].cls,3);pc(b[s].k1,s);if(qs[b[s].q].t.size()>3)pc(b[s].k2,s);}}return true;}
  // a certificate of logarithms (mod the prime Pm, then rational, then checked exactly).  F has just returned true from logs() on the same table, F.sup = parameters of the positive combination
  static constexpr int64_t Pm=2147483647;static int64_t pw(int64_t a,int64_t e){int64_t r=1;a%=Pm;for(;e;e>>=1,a=a*a%Pm)if(e&1)r=r*a%Pm;return r;}
  static bool rr(int64_t v,int64_t&a,int64_t&b){int64_t r0=Pm,r1=v,s0=0,s1=1;while(r1>30000){int64_t q=r0/r1;r0-=q*r1;std::swap(r0,r1);s0-=q*s1;std::swap(s0,s1);}a=r1;b=s1;if(b<0){a=-a;b=-b;}return b>0&&b<30000;}
  bool E(FE&F,Big&o,int tries){int D=0;static int pa[729][2];static int ent[400];memset(pa,-1,sizeof pa);std::map<int,int> ce;auto&t=*T;auto rk=[](int p,int u){return u<p?u:u-1;};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int b=F.bsx[i][j];if(b<0)continue;D=std::max(D,b+(t[i][j]==3?9:4));for(int u=0;u<3;u++)for(int w=0;w<3;w++){int d=27*(3*i+u)+3*j+w;if(t[i][j]==3){pa[d][0]=b+3*u+w;ent[b+3*u+w]=d;continue;}int P=t[i][j],q=t[j][i];if(u==P&&w==q)continue;if(w==q){pa[d][0]=b+rk(P,u);ent[b+rk(P,u)]=d;}else if(u==P){pa[d][0]=b+2+rk(q,w);ent[b+2+rk(q,w)]=d;}else{pa[d][0]=b+1-rk(P,u);pa[d][1]=b+3-rk(q,w);}}}
    VI two;for(size_t i=0;i<qs.size();i++)if(qs[i].t.size()==2){if(qs[i].e%16!=9)two.push_back(i);else ce[qs[i].e>>4]=i;}
    size_t best=1e9;std::map<int,int64_t> by,bl;int S=F.sup.size();
    std::vector<std::vector<int>> R0;std::map<VI,char> sn;VI ow;for(int i:two){VI r(D);bool ok=true;for(int k=0;k<2;k++)for(int d:qs[i].t[k].second)for(int z:{pa[d][0],pa[d][1]})if(z>=0)r[z]+=k?-1:1;(void)ok;VI m=r;for(int&z:m)z=-z;if(r==m||sn.count(r)||sn.count(m))continue;sn[r]=1;R0.push_back(r);ow.push_back(i);}
    VI ord(R0.size());std::iota(ord.begin(),ord.end(),0);
    for(int tr=0;tr<tries;tr++){mix(ord,rg);if(tr%2==0)std::stable_sort(ord.begin(),ord.end(),[&](int a,int b){int x=0,y=0;for(int z:R0[a])x+=abs(z);for(int z:R0[b])y+=abs(z);return x<y;});
      if(tr>=2&&by.size()){std::stable_partition(ord.begin(),ord.end(),[&](int a){return by.count(ow[a])>0;});}
      std::vector<std::vector<int64_t>> A;VI pc,src;auto redu=[&](std::vector<int64_t>&r){for(size_t k=0;k<A.size();k++){int64_t f=r[pc[k]];if(!f)continue;f=Pm-f;size_t L=D+k+1;const int64_t*a=A[k].data();int64_t*q=r.data();for(int z=0;z<D;z++)if(a[z])q[z]=(q[z]+f*a[z])%Pm;for(size_t z=D;z<L;z++)if(a[z])q[z]=(q[z]+f*a[z])%Pm;}};
      for(int i:ord){std::vector<int64_t> r(2*D+1);for(int z=0;z<D;z++)r[z]=(R0[i][z]+Pm)%Pm;redu(r);int c=-1;for(int z=0;z<D;z++)if(r[z]){c=z;break;}if(c<0)continue;r[D+A.size()]=1;int64_t f=pw(r[c],Pm-2);for(auto&z:r)z=z*f%Pm;A.push_back(r);pc.push_back(c);src.push_back(i);}
      // residuals of the unit vectors; a relation among them
      std::vector<std::vector<int64_t>> U;for(int v:F.sup){std::vector<int64_t> r(2*D+1);r[v]=1;redu(r);U.push_back(r);}
      std::vector<int64_t> lam;if(F.supw.size()){std::vector<int64_t> l(S),r(D);bool g=true;for(int s=0;s<S&&g;s++){g=false;for(int d=1;d<5000;d++){double v=F.supw[s]*d;if(std::fabs(v-std::round(v))<1e-5*d&&std::round(v)>0){l[s]=(int64_t)std::llround(v)%Pm*pw(d,Pm-2)%Pm;g=true;break;}}for(int z=0;z<D;z++)r[z]=(r[z]+l[s]*U[s][z])%Pm;}for(auto z:r)if(z)g=false;if(g)lam=l;}
      std::vector<std::vector<int64_t>> B;VI bp;std::vector<std::vector<int64_t>> bl_;for(int s=0;s<S&&lam.empty();s++){std::vector<int64_t> r(U[s].begin(),U[s].begin()+D),l(S);l[s]=1;for(size_t k=0;k<B.size();k++){int64_t f=r[bp[k]];if(!f)continue;f=Pm-f;for(int z=0;z<D;z++)r[z]=(r[z]+f*B[k][z])%Pm;for(int z=0;z<S;z++)l[z]=(l[z]+f*bl_[k][z])%Pm;}int c=-1;for(int z=0;z<D;z++)if(r[z]){c=z;break;}if(c<0){lam=l;break;}int64_t f=pw(r[c],Pm-2);for(auto&z:r)z=z*f%Pm;for(auto&z:l)z=z*f%Pm;B.push_back(r);bp.push_back(c);bl_.push_back(l);}
      if(lam.empty())continue;int64_t den=1;bool ok=true;auto lc=[&](int64_t v){int64_t a,b;if(!rr(v,a,b)){ok=false;return;}den=den/std::__gcd(den,b)*b;if(den>(1<<18))ok=false;};
      std::vector<int64_t> y(A.size());for(int s=0;s<S;s++)if(lam[s])for(size_t k=0;k<A.size();k++)y[k]=(y[k]+lam[s]*U[s][D+k])%Pm; // e_v = residual - sum
      for(auto v:lam)if(ok&&v)lc(v);for(auto v:y)if(ok&&v)lc(v);if(!ok)continue;auto sg=[&](int64_t v){v=v*(den%Pm)%Pm;return v>Pm/2?v-Pm:v;};
      std::map<int,int64_t> Y,L;bool neg=false,po=false;for(int s=0;s<S;s++)if(lam[s]){int64_t v=sg(lam[s]);if(v<0)neg=true;else po=true;L[ent[F.sup[s]]]=v;}if(neg&&po)continue;
      for(size_t k=0;k<A.size();k++)if(y[k])Y[ow[src[k]]]=-sg(y[k]);if(neg){for(auto&q:L)q.second=-q.second;for(auto&q:Y)q.second=-q.second;}
      // sum Y_e (A_e - B_e) = sum L_d d in the parameters; now the entries with two parameters
      std::map<int,int64_t> co;for(auto&q:Y)for(int k=0;k<2;k++)for(int d:qs[q.first].t[k].second)co[d]+=k?-q.second:q.second;
      std::map<int,int64_t> Z=Y;for(auto&q:co)if(q.second&&pa[q.first][1]>=0){auto it=ce.find((q.first%27)+32*(q.first/27));if(it==ce.end()){ok=false;break;}auto&e=qs[it->second];int k=e.t[0].second.size()==1?0:1;Z[it->second]+=k?q.second:-q.second;}
      if(!ok)continue;co.clear();for(auto&q:Z)for(int k=0;k<2;k++)for(int d:qs[q.first].t[k].second)co[d]+=k?-q.second:q.second;for(auto&q:L)co[q.first]-=q.second;for(auto&q:co)if(q.second)ok=false;if(!ok){continue;}
      int64_t g=0;for(auto&q:Z)g=std::__gcd(g,(int64_t)std::llabs(q.second));for(auto&q:L)g=std::__gcd(g,q.second);for(auto it=Z.begin();it!=Z.end();){it->second/=g;if(!it->second)it=Z.erase(it);else ++it;}for(auto&q:L)q.second/=g;
      if(Z.size()<best){best=Z.size();by=Z;bl=L;}}
    if(best>255||bl.size()>255)return false;int64_t mx=1,sm=0;for(auto&q:by)mx=std::max(mx,(int64_t)std::llabs(q.second)),sm+=2*std::llabs(q.second);for(auto&q:bl)mx=std::max(mx,q.second),sm+=q.second;if(sm>=(1<<20))return false;int W=1;while(mx>>W)W++;
    nE++;sE+=best;o.put(1,2);o.put(best,8);o.put(bl.size(),8);o.put(W,8);for(auto&q:bl){o.put(mr(q.first%27),5);o.put(mr(q.first/27),5);o.put(q.second,W);}for(auto&q:by){o.put(me(qs[q.first].e),14);o.put(q.second>0,1);o.put(std::llabs(q.second),W);}return true;}
};
