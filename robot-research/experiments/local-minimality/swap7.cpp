// CEGAR: is there a KS system with <=N rays, at most m of them outside base set C ?
// usage: swap base.txt m N seed [minnew] [ext] ; base lines: 6 ints  x+x'r y+y'r z+z'r, first line: d (r=sqrt d)
#include <cadical.hpp>
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; typedef vector<int> VI;
static L DD=2;
struct Q{L a,b;}; 
static Q operator*(Q x,Q y){return{x.a*y.a+DD*x.b*y.b,x.a*y.b+x.b*y.a};}
static Q operator-(Q x,Q y){return{x.a-y.a,x.b-y.b};}
static Q operator+(Q x,Q y){return{x.a+y.a,x.b+y.b};}
static bool Z(Q x){return x.a==0&&x.b==0;}
typedef array<Q,3> V;
static L gc(L a,L b){if(a<0)a=-a;if(b<0)b=-b;while(b){L t=a%b;a=b;b=t;}return a;}
static V nrm(V v){L g=0;for(auto&q:v){g=gc(g,q.a);g=gc(g,q.b);}if(g>1)for(auto&q:v){q.a/=g;q.b/=g;}
  for(auto&q:v){L m=max(q.a<0?-q.a:q.a,q.b<0?-q.b:q.b);if(m>((L)1<<40)){fprintf(stderr,"overflow\n");exit(3);}}return v;}
static V cr(const V&a,const V&b){return nrm({a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]});}
static bool zero(const V&v){return Z(v[0])&&Z(v[1])&&Z(v[2]);}
static bool orth(const V&a,const V&b){return Z(a[0]*b[0]+a[1]*b[1]+a[2]*b[2]);}
static bool par(const V&a,const V&b){return zero(cr(a,b));}
static string S(const V&v){string s;for(auto&q:v){s+=to_string((long long)q.a);if(q.b!=0)s+="+"+to_string((long long)q.b)+"r";s+=" ";}return s;}
CaDiCaL::Solver sol; int nv=0; long ncl=0;
int nw(){return ++nv;}
void cl(const VI&c){for(int l:c)sol.add(l);sol.add(0);ncl++;}
void atmost(const VI&x,int k){ // sequential
  int n=x.size();if(n<=k)return; vector<VI> s(n,VI(k+1));
  for(int i=0;i<n;i++){for(int j=1;j<=k;j++)s[i][j]=nw();
    if(k>=1)cl({-x[i],s[i][1]});
    if(i){for(int j=1;j<=k;j++)cl({-s[i-1][j],s[i][j]});for(int j=2;j<=k;j++)cl({-x[i],-s[i-1][j-1],s[i][j]});
      if(k>=1)cl({-x[i],-s[i-1][k]});}
    if(k==0)cl({-x[i]});}}
void atleast_if(int g,const VI&x,int k){ // g -> sum x>=k
  int n=x.size(); if(n<k){cl({-g});return;}
  vector<VI> s(n,VI(k+1)); // s[i][j] -> sum_{<=i}>=j
  for(int i=0;i<n;i++)for(int j=1;j<=k;j++){s[i][j]=nw(); if(i==0){if(j==1)cl({-s[0][1],x[0]});else cl({-s[0][j]});}
    else{cl({-s[i][j],s[i-1][j],x[i]}); if(j>1)cl({-s[i][j],s[i-1][j],s[i-1][j-1]});}}
  cl({-g,s[n-1][k]});}
int nc,nf,m; vector<V> F; vector<vector<char>> ad; 
int main(int ac,char**av){
  ifstream in(av[1]);int M=atoi(av[2]);m=getenv("W")?atoi(getenv("W")):M;bool exact=getenv("W");int N=atoi(av[3]);int seed=atoi(av[4]);int minnew=ac>5?atoi(av[5]):0;
  sol.set("quiet",1);sol.set("seed",seed);
  long long d;in>>d;DD=d;long long a[6];while(in>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]>>a[5])F.push_back(nrm({Q{a[0],a[1]},Q{a[2],a[3]},Q{a[4],a[5]}}));
  nc=F.size();mt19937 rng(seed);
  for(int i=0;i<nc;i++)for(int j=0;j<i;j++){V x=cr(F[i],F[j]);bool ok=!zero(x);for(auto&y:F)if(ok&&par(x,y))ok=false;if(ok)F.push_back(x);}
  if(getenv("DSET")){F.resize(nc);ifstream g(getenv("DSET"));while(g>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]>>a[5])F.push_back(nrm({Q{a[0],a[1]},Q{a[2],a[3]},Q{a[4],a[5]}}));}
  int nu=F.size();
  if(getenv("UNIV")){ifstream g(getenv("UNIV"));while(g>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]>>a[5])F.push_back(nrm({Q{a[0],a[1]},Q{a[2],a[3]},Q{a[4],a[5]}}));}
  nf=F.size();ad.assign(nf,vector<char>(nf,0));
  vector<pair<int,int>> E;vector<array<int,3>> T;
  for(int i=0;i<nf;i++)for(int j=0;j<nf;j++)if(i!=j&&orth(F[i],F[j])){ad[i][j]=1;if(i<j)E.push_back({i,j});}
  for(auto&e:E)for(int k=e.second+1;k<nf;k++)if(ad[e.first][k]&&ad[e.second][k])T.push_back({e.first,e.second,k});
  // symmetries
  auto key=[&](V v){ /* projective key: divide by first nonzero (exact in Q(sqrt d)) */ int k=0;while(Z(v[k]))k++;Q c={v[k].a,-v[k].b};V w={v[0]*c,v[1]*c,v[2]*c};w=nrm(w);L t=w[k].a<0?-1:1;string s;for(auto&q:w){s+=to_string((long long)(t*q.a))+","+to_string((long long)(t*q.b))+";";}return s;};
  map<string,int> ix;for(int i=0;i<nf;i++)if(!ix.insert({key(F[i]),i}).second){printf("dup ray %d\n",i);return 5;}
  vector<VI> G;{int p[3]={0,1,2};do for(int s=0;s<4;s++){VI g(nf);bool ok=true;
      for(int i=0;i<nf&&ok;i++){V v;for(int k=0;k<3;k++){v[k]=F[i][p[k]];if(k&&(s>>(k-1)&1)){v[k].a=-v[k].a;v[k].b=-v[k].b;}}
        int f=-1;auto it=ix.find(key(v));if(it!=ix.end())f=it->second;if(f>=0&&((f<nc)!=(i<nc)||(f<nu)!=(i<nu)))f=-1; if(f<0)ok=false;else g[i]=f;}
      if(ok)G.push_back(g);}while(next_permutation(p,p+3));}
  printf("C %d D %d wild %d fixed edges %zu triples %zu sym %zu w %d m %d N %d minnew %d\n",nc,nu-nc,nf-nu,E.size(),T.size(),G.size(),m,M,N,minnew);fflush(stdout);
  int n=nf+m; VI x(n);for(auto&v:x)v=nw();
  vector<VI> e(n,VI(n,0)); // edge vars for slots
  for(int i=nf;i<n;i++)for(int j=0;j<i;j++){e[i][j]=e[j][i]=nw();cl({-e[i][j],x[i]});cl({-e[i][j],x[j]});}
  map<array<int,3>,int> tv;
  auto addT=[&](int a,int b,int c){array<int,3> t={a,b,c};sort(t.begin(),t.end());int v=tv[t]=nw();
    for(int k=0;k<3;k++)cl({-v,x[t[k]]});
    for(int k=0;k<3;k++)for(int l=0;l<k;l++)if(e[t[k]][t[l]])cl({-v,e[t[k]][t[l]]});};
  for(auto&t:T)addT(t[0],t[1],t[2]);
  for(int i=nf;i<n;i++)for(auto&q:E)addT(i,q.first,q.second);
  for(int i=nf;i<n;i++)for(int j=nf;j<i;j++)for(int k=0;k<j;k++)addT(i,j,k);
  vector<VI> TV(n);for(auto&t:tv)for(int v:t.first)TV[v].push_back(t.second);
  for(int v=0;v<n;v++){VI c={-x[v]};c.insert(c.end(),TV[v].begin(),TV[v].end());cl(c);
    VI nb;for(int u=0;u<n;u++)if(u!=v){if(e[u][v])nb.push_back(e[u][v]);else if(u<nf&&v<nf&&ad[u][v])nb.push_back(x[u]);}
    atleast_if(x[v],nb,3);}
  VI all(x.begin(),x.end()),nw_(x.begin()+nc,x.end());atmost(all,N);atmost(nw_,M);if(getenv("WCAP")&&nf>nu){VI q(x.begin()+nu,x.begin()+nf);int wc=atoi(getenv("WCAP"));atmost(q,wc);if(getenv("WMIN")){int g=nw();cl({g});atleast_if(g,q,atoi(getenv("WMIN")));}}if(exact)for(int i=nf;i<n;i++)cl({x[i]});
  if(minnew){int g=nw();cl({g});atleast_if(g,nw_,minnew);}
  for(int i=nf;i<n;i++){for(int c=0;c<nc;c++)for(int c2=0;c2<c;c2++)cl({-e[i][c],-e[i][c2]});
    if(i>nf&&!getenv("COMPS")){cl({-x[i],x[i-1]});for(int c=0;c<nc;c++){VI q={-e[i][c]};for(int k=c;k<nc;k++)q.push_back(e[i-1][k]);cl(q);}}}
  if(getenv("TRI")){for(int i=nf;i<n;i++){for(int j=nf;j<i;j++)cl({e[i][j]});VI q;for(int u=0;u<nf;u++)q.push_back(e[i][u]);atmost(q,1);}}
  if(!getenv("COMPS"))for(int u=0;u<nf;u++)for(int v=nc;v<nf;v++)if(u<v){V y=cr(F[u],F[v]);bool f=false;for(int k=0;k<nf&&!f;k++)f=par(y,F[k]);
     if(f)for(int i=nf;i<n;i++)cl({-e[i][u],-e[i][v]});}
  bool st=getenv("STATIC");long L3=0;
  if(st){vector<VI> cop;for(int u=0;u<nf;u++)for(int v=max(u+1,nc);v<nf;v++){V y=cr(F[u],F[v]);bool f=false;for(int k=0;k<nf&&!f;k++)f=par(y,F[k]);if(f)continue;
     bool more=false;for(int k=0;k<nf;k++)if(k!=u&&k!=v){if(!orth(F[k],y)){for(int i=nf;i<n;i++)cl({-e[i][u],-e[i][v],-e[i][k]});}else more=true;}
     if(more)L3++;}
     printf("pairs with third nbr %ld\n",L3);}
  typedef vector<pair<int,int>> Pat; // edges with at least one slot
  long nlem=0,ncol=0,it=0,npar=0;
  auto lemma=[&](Pat p){nlem++;sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());
    VI us;for(auto&q:p){if(q.first>=nf)us.push_back(q.first);if(q.second>=nf)us.push_back(q.second);}sort(us.begin(),us.end());us.erase(unique(us.begin(),us.end()),us.end());
    int k=us.size();VI pm(m);iota(pm.begin(),pm.end(),0);set<VI> seen,done;
    do{VI h(pm.begin(),pm.begin()+k);if(!seen.insert(h).second)continue;
      for(auto&g:G){VI c;auto M=[&](int v){return v<nf?g[v]:nf+h[lower_bound(us.begin(),us.end(),v)-us.begin()];};
        for(auto&q:p)c.push_back(-e[M(q.first)][M(q.second)]);sort(c.begin(),c.end());if(done.insert(c).second)cl(c);}
    }while(next_permutation(pm.begin(),pm.end()));};
  auto t0=time(0);set<pair<int,int>> bulk;
  // components mode, grouped: signature = set of e-variables true; a group is tested through the UNION of its edges (more edges = harder to colour, so sound)
  struct Cp{vector<VI> nb;VI in;VI off;vector<V> K;};vector<Cp> comps;struct Gr{int lo,hi;};vector<Gr> stk;long nsol=0,ngr=0;VI asv;int BL=getenv("BL")?atoi(getenv("BL")):32;
  vector<vector<char>> pot(n,vector<char>(n,0));
  auto load=[&](Gr g){asv.clear();for(int i=nf;i<n;i++)for(int j=0;j<n;j++)pot[i][j]=pot[j][i]=0;set<int> on;map<int,int> off;for(int c=g.lo;c<g.hi;c++){auto&C=comps[c];for(int i=0;i<m;i++)for(int u:C.nb[i])on.insert(e[nf+i][u]);for(int i=0,t=0;i<m;i++)for(int j=0;j<i;j++,t++)if(C.in[t])on.insert(e[nf+i][nf+j]);for(int u:C.off)off[u]++;}
    for(int i=nf;i<n;i++)for(int j=0;j<i;j++)if(!on.count(e[i][j]))asv.push_back(-e[i][j]);else pot[i][j]=pot[j][i]=1;  // edges of the union stay free: the solver may use any subset
    for(auto&q:off)if(q.second==g.hi-g.lo)asv.push_back(-x[q.first]);};
  if(getenv("COMPS")){ifstream g(getenv("COMPS"));vector<V> K;while(g>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]>>a[5]){K.push_back({Q{a[0],a[1]},Q{a[2],a[3]},Q{a[4],a[5]}});
      if((int)K.size()==m){vector<pair<VI,V>> w;VI off;for(int i=0;i<m;i++){int cc=0;VI l;for(int u=0;u<nf;u++){if(par(K[i],F[u])){if(u<nu){printf("comp ray in U\n");return 6;}off.push_back(u);}if(orth(K[i],F[u])){l.push_back(u);if(u<nc)cc++;}}
          if(cc>1){printf("comp ray with 2 C nbrs\n");return 6;}w.push_back({l,K[i]});}
        // slot order: by number of internal neighbours, then neighbour lists
        auto w0=w;auto dg=[&](const V&v){int t=0;for(auto&q:w0)t+=orth(v,q.second);return t;}; // v.v>0
        sort(w.begin(),w.end(),[&](auto&p,auto&q){int s1=dg(p.second),s2=dg(q.second);return s1!=s2?s1>s2:p.first<q.first;});
        Cp C;C.off=off;C.K=K;for(int i=0;i<m;i++){C.nb.push_back(w[i].first);C.K[i]=w[i].second;for(int j=0;j<i;j++)C.in.push_back(orth(w[i].second,w[j].second));}
        comps.push_back(C);K.clear();}}
    sort(comps.begin(),comps.end(),[](const Cp&a,const Cp&b){return a.in!=b.in?a.in<b.in:a.nb<b.nb;});
    int nn=comps.size();for(int i=0;i<nn;){int j=i;while(j<nn&&j-i<BL&&comps[j].in==comps[i].in)j++;stk.push_back({i,j});i=j;}
    printf("components %d start groups %zu\n",nn,stk.size());fflush(stdout);if(!nn)return 0;ngr=stk.size();load(stk.back());}
  long done=0;
  while(true){it++;
    if(comps.size()){if(stk.empty()){printf("ALL %zu COMPONENTS DONE w %d m %d N %d: iterations %ld colclauses %ld solves %ld cpu %.0f\n",comps.size(),m,M,N,it,ncol,nsol,clock()/1e6);return 0;}
      for(int l:asv)sol.assume(l);nsol++;}
    int r=sol.solve();
    if(comps.size()&&it%200==0){printf("it %ld done %ld stack %zu cpu %.0f\n",it,done,stk.size(),clock()/1e6);fflush(stdout);}
    if(comps.size()&&r==20){done+=stk.back().hi-stk.back().lo;stk.pop_back();if(!stk.empty())load(stk.back());continue;}
    if(it%100==0&&!getenv("COMPS")){printf("it %ld lem %ld col %ld par %ld cl %ld cpu %.0f\n",it,nlem,ncol,npar,ncl,clock()/1e6);fflush(stdout);}
    if(r==20){printf("UNSAT w %d m %d N %d: iterations %ld lemmas %ld colclauses %ld parametric %ld time %.0f cpu\n",m,M,N,it,nlem,ncol,npar,clock()/1e6);return 0;}
    VI X;for(int v=0;v<n;v++)if(sol.val(x[v])>0)X.push_back(v);
    auto adj=[&](int u,int v)->bool{if(e[u][v])return sol.val(e[u][v])>0;return ad[u][v];};
    vector<vector<char>> A(n,vector<char>(n,0));for(int u:X)for(int v:X)if(u!=v&&((comps.size()&&(u>=nf||v>=nf))?pot[u][v]:adj(u,v)))A[u][v]=1;
    // colouring first
    vector<array<int,3>> XT;for(int i:X)for(int j:X)if(j>i&&A[i][j])for(int k:X)if(k>j&&A[i][k]&&A[j][k])XT.push_back({i,j,k});
    VI col(n,-1);shuffle(XT.begin(),XT.end(),rng);
    vector<VI> tr(n);
    function<bool()> rec=[&]()->bool{int bi=-1,bf=9;
      for(int i=0;i<(int)XT.size();i++){int fr=0;bool one=false;for(int v:XT[i]){if(col[v]==1)one=true;else if(col[v]==-1)fr++;}
        if(one)continue;if(fr<bf){bf=fr;bi=i;if(!fr)return false;}}
      if(bi<0)return true;
      int s0=rng()%3;VI lz;
      for(int s=0;s<3;s++){int v=XT[bi][(s+s0)%3];if(col[v]!=-1)continue;VI ch;col[v]=1;ch.push_back(v);
        for(int u:X)if(A[u][v]&&col[u]==-1){col[u]=0;ch.push_back(u);}
        if(rec())return true;for(int u:ch)col[u]=-1;
        col[v]=0; // v excluded in later branches
        lz.push_back(v);}
      for(int v:lz)col[v]=-1;
      return false;};
    bool colr=rec();
    if(colr){for(auto&t:XT)if(col[t[0]]!=1&&col[t[1]]!=1&&col[t[2]]!=1)abort();for(int u:X)for(int v:X)if(A[u][v]&&col[u]==1&&col[v]==1)abort();}
    if(colr){ // extend to maximal independent on fixed rays
      for(int rep=0;rep<6;rep++){
        vector<char> I(n,0);for(int v:X)if(col[v]==1)I[v]=1;
        vector<char> bl(nf,0);for(int v=0;v<nf;v++)if(I[v])for(int u=0;u<nf;u++)if(ad[u][v])bl[u]=1;
        int cms=0;if(comps.size())for(int i=0;i<m;i++)if(col[nf+i]==1){cms|=1<<i;for(int u=0;u<nf;u++)if(pot[nf+i][u]&&!I[u])bl[u]=1;}
        vector<char> hit(T.size(),0);VI w(nf);
        while(true){ // greedy: ray hitting most unhit triples, random tie
          fill(w.begin(),w.end(),0);for(auto&t:T)if(!I[t[0]]&&!I[t[1]]&&!I[t[2]])for(int v:t)w[v]+=(4)+((t[0]<nc)+(t[1]<nc)+(t[2]<nc))*4;
          int b=-1,bw=-1;for(int v=0;v<nf;v++)if(!I[v]&&!bl[v]){int q=w[v]*8+rng()%24;if(q>bw){bw=q;b=v;}}
          if(b<0)break;I[b]=1;if(bl[b])abort();for(int u=0;u<nf;u++)if(ad[u][b])bl[u]=1;}
        VI base;
        set<VI> Is;
        for(auto&g:G){VI J;for(int v=0;v<nf;v++)if(I[v])J.push_back(g[v]);sort(J.begin(),J.end());Is.insert(J);}
        for(auto&J:Is){vector<char> K(n,0);for(int v:J)K[v]=1;
          int c0=0;
          for(int ms=0;ms<(1<<m);ms++){if(comps.size()&&ms!=cms)continue; for(int i=0;i<m;i++)K[nf+i]=ms>>i&1;
            VI c;for(auto&t:tv)if(!K[t.first[0]]&&!K[t.first[1]]&&!K[t.first[2]])c.push_back(t.second);
            for(int i=nf;i<n;i++)if(K[i])for(int u=0;u<i;u++)if(K[u])c.push_back(e[i][u]);
            cl(c);ncol++;}}
        if(!m&&rep>2)break;
      }
      // still also learn geometry lemmas from this model (cheap)
    }
    if(comps.size()){if(!colr){Gr g=stk.back();stk.pop_back();
        if(g.hi-g.lo==1){printf("FOUND comp size %zu :",X.size());for(auto&k:comps[g.lo].K)printf(" [%s]",S(k).c_str());printf(" U:");for(int v:X)if(v<nf)printf(" %d",v);printf("\n");fflush(stdout);done++;}
        else{int md=(g.lo+g.hi)/2;stk.push_back({g.lo,md});stk.push_back({md,g.hi});}
        if(!stk.empty())load(stk.back());}continue;}
    // geometry of slots
    bool bad=false;
    {int sl=0;for(int v:X)if(v>=nf)sl++;
      vector<char> det(n,0);vector<V> P(n);vector<Pat> why(n);
      for(int v:X)if(v<nf){det[v]=1;P[v]=F[v];}
      bool ch=true;
      while(ch&&!bad){ch=false;for(int i:X)if(!det[i]){VI q;for(int u:X)if(A[i][u]&&det[u])q.push_back(u);
          if(q.size()>=2){int a=q[0],b=q[1];Pat p=why[a];p.insert(p.end(),why[b].begin(),why[b].end());p.push_back({i,a});p.push_back({i,b});
            V y=cr(P[a],P[b]);P[i]=y;why[i]=p;det[i]=1;ch=true;
            if(zero(y)){lemma(p);bad=true;break;}
            if(!st&&a<nf&&b<nf&&bulk.insert({min(a,b),max(a,b)}).second){bool any=false;for(int u=0;u<nf;u++)if(u!=a&&u!=b&&!orth(F[u],y)){Pat q2=p;q2.push_back({i,u});if(A[i][u])any=true;lemma(q2);}if(any){bad=true;break;}}
            for(int u=0;u<n&&!bad;u++)if(u!=i&&(u<nf||det[u])){
               if(par(u<nf?F[u]:P[u],y)){Pat q2=p;if(u>=nf)q2.insert(q2.end(),why[u].begin(),why[u].end());lemma(q2);bad=true;}
               else if(det[u]&&A[i][u]&&!orth(P[u],y)){Pat q2=p;if(u>=nf)q2.insert(q2.end(),why[u].begin(),why[u].end());q2.push_back({i,u});lemma(q2);bad=true;}}
            if(bad)break;}}}
      // C4 with undetermined
      if(!bad)for(int i:X)for(int j:X)if(j>i&&!bad&&(!det[i]||!det[j])){VI q;for(int u:X)if(A[i][u]&&A[j][u])q.push_back(u);
          if(q.size()>=2){Pat p;for(int k=0;k<2;k++)for(int s:{i,j})if(s>=nf||q[k]>=nf)p.push_back({s,q[k]});lemma(p);bad=true;}}
      if(!bad&&!colr){
        int und=0;for(int i:X)und+=!det[i];
        printf("%s size %zu new",und?"PARAMETRIC":"FOUND",X.size());int nn=0;for(int v:X)nn+=v>=nc;printf(" %d edges ",nn);
        int ne=0;for(int i:X)for(int j:X)if(i<j&&A[i][j])ne++;printf("%d ; removed",ne);for(int c=0;c<nc;c++)if(sol.val(x[c])<0)printf(" %d",c);
        printf(" ; new:");for(int v:X)if(v>=nc){printf(" [%d %s:",v,det[v]?S(P[v]).c_str():"?");for(int u:X)if(A[u][v])printf(" %d",u);printf("]");}printf("\n");fflush(stdout);
        if(!und){ if(!minnew)return 1; // block this X exactly by its new-ray set
            VI c;for(int v:X)if(v<nf)c.push_back(-x[v]);for(int v:X)if(v>=nf)for(int u:X)if(A[u][v])c.push_back(-e[u][v]);cl(c);continue;}
        npar++;Pat p;for(int i:X)if(i>=nf)for(int u:X)if(A[i][u])p.push_back({i,u});lemma(p);bad=true;}
    }
  }
}
