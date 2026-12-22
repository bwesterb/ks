// enumerate all wild configurations of size 1,2,3(connected, >=1 ray that is a cross product of two U rays) ; usage enumw base.txt prefix
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; static L DD;
struct Q{L a,b;};
static Q operator*(Q x,Q y){return{x.a*y.a+DD*x.b*y.b,x.a*y.b+x.b*y.a};}
static Q operator-(Q x,Q y){return{x.a-y.a,x.b-y.b};} static Q operator+(Q x,Q y){return{x.a+y.a,x.b+y.b};}
static bool Z(Q x){return x.a==0&&x.b==0;}
typedef array<long long,6> K; typedef array<Q,3> V;
static L gc(L a,L b){if(a<0)a=-a;if(b<0)b=-b;while(b){L t=a%b;a=b;b=t;}return a;}
static V red(V v){L g=0;for(auto&q:v){g=gc(g,q.a);g=gc(g,q.b);}if(g>1)for(auto&q:v){q.a/=g;q.b/=g;}return v;}
static V vec(const K&k){return{Q{k[0],k[1]},Q{k[2],k[3]},Q{k[4],k[5]}};}
static K key(V v){v=red(v);int k=0;while(k<3&&Z(v[k]))k++;if(k==3)return K{};Q c={v[k].a,-v[k].b};V w=red({v[0]*c,v[1]*c,v[2]*c});L t=w[k].a<0?-1:1;K r;
  for(int i=0;i<3;i++){L a=t*w[i].a,b=t*w[i].b;for(L z:{a,b})if(z>((L)1<<40)||z<-((L)1<<40)){fprintf(stderr,"overflow\n");exit(3);}r[2*i]=a;r[2*i+1]=b;}return r;}
static K cr(const K&x,const K&y){V a=vec(x),b=vec(y);return key({a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]});}
static bool ort(const K&x,const K&y){V a=vec(x),b=vec(y);return Z(a[0]*b[0]+a[1]*b[1]+a[2]*b[2]);}
struct D3{double x,y,z;}; static double sd;
static D3 d3(const K&k){double a=k[0]+k[1]*sd,b=k[2]+k[3]*sd,c=k[4]+k[5]*sd,n=sqrt(a*a+b*b+c*c);return{a/n,b/n,c/n};}
struct R{K k;D3 d;vector<int> u;int cn;bool tri;};
int nc;vector<K> U;vector<D3> UD;set<K> US;vector<vector<char>> G;
static bool o2(const K&a,const D3&x,const K&b,const D3&y){return fabs(x.x*y.x+x.y*y.y+x.z*y.z)<1e-7&&ort(a,b);}
static R mk(const K&k){R r;r.k=k;r.d=d3(k);r.cn=0;for(int i=0;i<(int)U.size();i++)if(o2(k,r.d,U[i],UD[i])){r.u.push_back(i);if(i<nc)r.cn++;}
  r.tri=false;for(int a:r.u)for(int b:r.u)if(G[a][b])r.tri=true;return r;}
static bool com(const R&a,const R&b){for(int x:a.u)if(binary_search(b.u.begin(),b.u.end(),x))return true;return false;}
int main(int ac,char**av){ifstream in(av[1]);long long d;in>>d;DD=d;sd=sqrt((double)d);long long a[6];while(in>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]>>a[5])U.push_back(key({Q{a[0],a[1]},Q{a[2],a[3]},Q{a[4],a[5]}}));
  nc=U.size();US.insert(U.begin(),U.end());set<K> CS=US;for(int i=0;i<nc;i++)for(int j=0;j<i;j++){K x=cr(U[i],U[j]);if(US.insert(x).second)U.push_back(x);}
  int n=U.size();for(auto&k:U)UD.push_back(d3(k));G.assign(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[i][j]=i!=j&&ort(U[i],U[j]);
  vector<function<K(const K&)>> S;{int p[3]={0,1,2};do for(int s=0;s<4;s++){array<int,3> q={p[0],p[1],p[2]};auto f=[q,s](const K&k){V v=vec(k),w;for(int i=0;i<3;i++){w[i]=v[q[i]];if(i&&(s>>(i-1)&1)){w[i].a=-w[i].a;w[i].b=-w[i].b;}}return key(w);};
    bool ok=true;for(int i=0;i<nc&&ok;i++)ok=CS.count(f(U[i]));if(ok)S.push_back(f);}while(next_permutation(p,p+3));}
  vector<R> L2;{set<K> s=US;for(int i=0;i<n;i++)for(int j=0;j<i;j++){K x=cr(U[i],U[j]);if(s.insert(x).second)L2.push_back(mk(x));}}
  string pre=av[2];set<K> ray;
  map<K,vector<K>> mem;auto im=[&](const K&k)->vector<K>&{auto&v=mem[k];if(v.empty())for(auto&f:S)v.push_back(f(k));return v;};
  auto out=[&](string nm,vector<vector<K>>&cs){set<vector<K>> o;for(auto&c:cs){vector<K> b;for(size_t g=0;g<S.size();g++){vector<K> t;for(auto&k:c)t.push_back(im(k)[g]);sort(t.begin(),t.end());if(b.empty()||t<b)b=t;}o.insert(b);}
    ofstream f(pre+"."+nm);for(auto&c:o){for(auto&k:c)for(auto t:k)f<<t<<" ";f<<"\n";}
    printf("%s %zu classes %zu\n",nm.c_str(),cs.size(),o.size());fflush(stdout);};
  printf("C %d U %d L2 %zu sym %zu\n",nc,n,L2.size(),S.size());fflush(stdout);
  auto wr=[&](string nm){ofstream f(pre+"."+nm);for(auto&k:ray){for(auto t:k)f<<t<<" ";f<<"\n";}printf("%s rays %zu\n",nm.c_str(),ray.size());};
  vector<vector<K>> c1,c2,c3;vector<R*> W1;for(auto&r:L2)if(r.u.size()>=3&&r.tri){c1.push_back({r.k});W1.push_back(&r);ray.insert(r.k);}
  out("c1",c1);wr("w1");
  int m=L2.size();
  for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(o2(L2[i].k,L2[i].d,L2[j].k,L2[j].d)){bool c=com(L2[i],L2[j]);if((c||L2[i].tri)&&(c||L2[j].tri)){c2.push_back({L2[i].k,L2[j].k});ray.insert(L2[i].k);ray.insert(L2[j].k);}}
  out("c2",c2);wr("w2");
  {vector<vector<K>> u;for(auto&c:c2)for(auto*w:W1)if(w->k!=c[0]&&w->k!=c[1]&&!ort(w->k,c[0])&&!ort(w->k,c[1]))u.push_back({c[0],c[1],w->k});out("u21",u);}
  // c3
  map<K,R> Y;for(auto&r:L2)if(r.tri)Y.emplace(r.k,r);for(auto&r:L2)for(int u:r.u){K y=cr(r.k,U[u]);if(!US.count(y)&&!Y.count(y))Y.emplace(y,mk(y));}
  set<vector<K>> C3;long np=0;
  for(auto&yy:Y){R&y=yy.second;if(y.cn>1||y.u.empty())continue;vector<pair<R*,bool>> g;for(auto&r:L2)if(r.k!=y.k&&o2(r.k,r.d,y.k,y.d)){bool c=com(r,y);if(c||r.tri)g.push_back({&r,c});}
    for(size_t i=0;i<g.size();i++)for(size_t j=0;j<i;j++)if(!ort(g[i].first->k,g[j].first->k)&&(y.tri||g[i].second||g[j].second)){vector<K> t={y.k,g[i].first->k,g[j].first->k};sort(t.begin(),t.end());C3.insert(t);np++;}}
  long nt=0;
  for(auto&s:L2)for(int u=0;u<n;u++){if(ort(s.k,U[u]))continue; // x=s x u; if s orth u then x still valid
      K x=cr(s.k,U[u]);if(US.count(x))continue;K z=cr(s.k,x);if(US.count(z))continue;D3 dz=d3(z);bool h=false;for(int i=0;i<n&&!h;i++)h=o2(z,dz,U[i],UD[i]);if(!h)continue;vector<K> t={s.k,x,z};sort(t.begin(),t.end());if(C3.insert(t).second)nt++;}
  for(auto&s:L2)for(int u:s.u){K x=cr(s.k,U[u]);if(US.count(x))continue; /* z=u in U: not a wild triangle */ }
  for(auto&c:C3)for(auto&k:c)ray.insert(k);
  c3.assign(C3.begin(),C3.end());printf("paths %ld triangles %ld\n",np,nt);out("c3",c3);wr("w3");

  if(ac<4)return 0;
  // c4: connected wild components of size 4, except the paw whose triangle has no ray in L2, s without U-neighbour (covered by TRI+UNIV w1)
  for(auto&k:US)Y.erase(k);
  typedef vector<pair<R*,bool>> GL;map<K,GL> gm;
  vector<R*> LT;for(auto&r:L2)if(r.tri)LT.push_back(&r);printf("L2tri %zu Y %zu\n",LT.size(),Y.size());
  auto gl=[&](R&y)->GL&{auto it=gm.find(y.k);if(it!=gm.end())return it->second;GL&g=gm[y.k];for(auto&r:L2)if(r.k!=y.k&&o2(r.k,r.d,y.k,y.d)){bool c=com(r,y);if(c||r.tri)g.push_back({&r,c});}return g;};
  set<vector<K>> C4;long ns=0,npa=0,npb=0,nw1=0,nw2=0;auto NO=[&](const K&a,const K&b){return a!=b&&!ort(a,b);};
  auto add=[&](K a,K b,K c,K d){vector<K> t={a,b,c,d};sort(t.begin(),t.end());return C4.insert(t).second?1:0;};
  for(auto&yy:Y){R&y=yy.second;auto&g=gl(y);for(size_t i=0;i<g.size();i++)for(size_t j=0;j<i;j++)if(NO(g[i].first->k,g[j].first->k))for(size_t l=0;l<j;l++)if((y.tri||g[i].second||g[j].second||g[l].second)&&NO(g[i].first->k,g[l].first->k)&&NO(g[j].first->k,g[l].first->k))ns+=add(y.k,g[i].first->k,g[j].first->k,g[l].first->k);}
  printf("star %ld\n",ns);fflush(stdout);
  {vector<R*> yv;for(auto&yy:Y)if(!yy.second.u.empty())yv.push_back(&yy.second);
   for(size_t i=0;i<yv.size();i++)for(size_t j=0;j<i;j++){R&b=*yv[i],&c=*yv[j];if(!o2(b.k,b.d,c.k,c.d))continue;bool bc=com(b,c);auto&ga=gl(b);auto&gd=gl(c);
     for(auto&a:ga)if(a.first->k!=c.k&&(b.tri||a.second||bc)&&NO(a.first->k,c.k))for(auto&d:gd)if(d.first->k!=b.k&&(c.tri||d.second||bc)&&NO(d.first->k,b.k)&&NO(d.first->k,a.first->k))npa+=add(a.first->k,b.k,c.k,d.first->k);}}
  printf("path A %ld\n",npa);fflush(stdout);
  {auto doB=[&](R&a,const K&b,int u){K c=cr(b,U[u]);if(US.count(b)||US.count(c)||c==a.k||ort(a.k,c))return;auto it=Y.find(c);
      auto f=[&](const K&d){if(d!=a.k&&d!=b&&d!=c&&NO(d,b)&&NO(d,a.k))npb+=add(a.k,b,c,d);};
      if(it!=Y.end()){for(auto&d:gl(it->second))f(d.first->k);}else{D3 dc=d3(c);for(auto*d:LT)if(o2(d->k,d->d,c,dc))f(d->k);}};
   for(auto*a:LT)for(int u=0;u<n;u++)doB(*a,cr(a->k,U[u]),u);
   for(auto&a:L2)for(int v:a.u){K b=cr(a.k,U[v]);if(US.count(b))continue;for(int u:Y.at(b).u)doB(a,b,u);}}
  printf("path B %ld\n",npb);fflush(stdout);
  {set<K> SS;for(auto&yy:Y)SS.insert(yy.first);for(auto*p:LT)for(int u=0;u<n;u++){K s=cr(p->k,U[u]);if(!US.count(s))SS.insert(s);}
   printf("paw centres %zu\n",SS.size());fflush(stdout);
   for(auto&s:SS){D3 ds=d3(s);vector<pair<K,K>> tr;set<K> dn;
      // numeric filter: directions s x u in the plane
      vector<D3> pr;vector<int> id;for(int v=0;v<n;v++){double t=ds.x*UD[v].x+ds.y*UD[v].y+ds.z*UD[v].z;D3 q{UD[v].x-t*ds.x,UD[v].y-t*ds.y,UD[v].z-t*ds.z};double l=sqrt(q.x*q.x+q.y*q.y+q.z*q.z);q.x/=l;q.y/=l;q.z/=l;pr.push_back(q);}
      for(int v=0;v<n;v++)for(int w=0;w<v;w++)if(fabs(pr[v].x*pr[w].x+pr[v].y*pr[w].y+pr[v].z*pr[w].z)<1e-7){K x=cr(s,U[v]),z=cr(s,U[w]);if(ort(x,z)&&!US.count(x)&&!US.count(z)&&!dn.count(x)){dn.insert(x);dn.insert(z);tr.push_back({x,z});}}
      if(tr.empty())continue;
      auto it=Y.find(s);auto f=[&](const K&p){for(auto&t:tr)if(p!=t.first&&p!=t.second)nw1+=add(s,t.first,t.second,p);};
      if(it!=Y.end()){for(auto&g:gl(it->second))f(g.first->k);}else for(auto*p:LT)if(o2(p->k,p->d,s,ds))f(p->k);}
   printf("paw 1 %ld\n",nw1);fflush(stdout);
   for(auto*p:LT)for(auto&x:L2){if(x.k==p->k)continue;K s=cr(p->k,x.k);if(US.count(s)||SS.count(s))continue;K z=cr(s,x.k);if(US.count(z)||z==p->k)continue;D3 dz=d3(z);bool h=false;for(int i=0;i<n&&!h;i++)h=o2(z,dz,U[i],UD[i]);if(h&&!ort(p->k,x.k))nw2+=add(s,x.k,z,p->k);}
   printf("paw 2 %ld\n",nw2);fflush(stdout);}
  // signature classes: internal graph + adjacency to U, up to the symmetry group
  {map<K,int> ui;for(int i=0;i<n;i++)ui[U[i]]=i;vector<vector<int>> P;for(auto&f:S){vector<int> p;for(int i=0;i<n;i++)p.push_back(ui.at(f(U[i])));P.push_back(p);}
   map<K,vector<int>> nb;auto N=[&](const K&k)->vector<int>&{auto it=nb.find(k);if(it!=nb.end())return it->second;return nb[k]=mk(k).u;};
   map<vector<vector<int>>,vector<K>> sg;for(auto&c:C4){vector<vector<int>> best;for(auto&p:P){vector<vector<int>> b0;vector<vector<int>> w(4);for(int i=0;i<4;i++){for(int u:N(c[i]))w[i].push_back(p[u]);sort(w[i].begin(),w[i].end());}
        int o[4]={0,1,2,3};do{vector<vector<int>> t;for(int i=0;i<4;i++)t.push_back(w[o[i]]);vector<int> e;for(int i=0;i<4;i++)for(int j=0;j<i;j++)e.push_back(ort(c[o[i]],c[o[j]]));t.push_back(e);if(b0.empty()||t<b0)b0=t;}while(next_permutation(o,o+4));
        if(best.empty()||b0<best)best=b0;}sg.emplace(best,c);}
   ofstream f(pre+".c4");for(auto&q:sg){for(auto&k:q.second)for(auto t:k)f<<t<<" ";f<<"\n";}printf("c4 %zu signature classes %zu\n",C4.size(),sg.size());}
}
