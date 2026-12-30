// Searches a certificate for one interval test.  Input: lines "n  m_0 .. m_{n-1}" (rows of right angles as bit masks, n <= 32).
// Output per line: the setting that won, the number of steps, the steps as numbers (format: Cert.lean); or "FAIL".
// Lean checks every step, so this program need not be trusted.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll One=1<<23;
#ifndef LONG_STEPS
#define LONG_STEPS 6000 // certificates longer than this are searched again with more settings
#endif
ll TH=1; struct Fact{int i,j,up;ll v;int op,a,b,c,d,r1,r2;};
int n; unsigned g[32];
struct R{int op,a,b,c,d,x,y,z;}; // op 0 sum: a b c base, d other; 1 pair: edge a b, other d; 2 path a-b-c-d
vector<R> rules; vector<Fact> F; int id_[32][32],m; vector<pair<int,int>> vars;
typedef vector<array<int,2>> Cur; // [0]=upper fact,[1]=lower fact; 0 default
bool E(int i,int j){return g[i]>>j&1;}
ll U(const Cur&c,int v){int f=c[v][0]; if(f) return F[f].v; return E(vars[v].first,vars[v].second)?0:One;}
ll L(const Cur&c,int v){int f=c[v][1]; return f?F[f].v:0;}
struct Node{bool split=false;int u=0,l=0,v=0;ll c=0;int al=0,ar=0;shared_ptr<Node> L,R; };
typedef shared_ptr<Node> P; int cu,cl,cv; // contradiction
bool setU(Cur&c,int v,ll val,int op,int a,int b,int cc,int d,int r1,int r2){
  if(val<0)val=0; if(val>=U(c,v)||(val>=L(c,v)&&U(c,v)-val<TH))return false; F.push_back({vars[v].first,vars[v].second,1,val,op,a,b,cc,d,r1,r2}); c[v][0]=F.size()-1; return true;}
bool setL(Cur&c,int v,ll val,int op,int a,int b,int cc,int d,int r1,int r2){
  if(val<=L(c,v)||(val<=U(c,v)&&val-L(c,v)<TH))return false; F.push_back({vars[v].first,vars[v].second,0,val,op,a,b,cc,d,r1,r2}); c[v][1]=F.size()-1; return true;}
#define BAD(v) if(U(c,v)<L(c,v)){cv=v;cu=c[v][0];cl=c[v][1];return true;}
ll cd(ll x,ll y){return (x+y-1)/y;}
int MING=16,PASS=32;
bool dead(Cur&c){ // contract; true if contradiction
  ll prev=-1; for(int p=0;p<PASS;p++){
    for(auto&r:rules){
      if(r.op==0){
        // x=csq(d,a)
        if(setU(c,r.x,One-L(c,r.y)-L(c,r.z),1,r.a,r.b,r.c,r.d,c[r.y][1],c[r.z][1])) BAD(r.x)
        if(setL(c,r.x,One-U(c,r.y)-U(c,r.z),2,r.a,r.b,r.c,r.d,c[r.y][0],c[r.z][0])) BAD(r.x)
      } else if(r.op==1){
        if(setU(c,r.x,One-L(c,r.y),3,r.a,r.b,0,r.d,c[r.y][1],0)) BAD(r.x)
      } else {
        // z=csq(a,d), x=csq(a,c), y=csq(b,d)
        if(setU(c,r.z,cd((One-L(c,r.x))*(One-L(c,r.y)),One),4,r.a,r.b,r.c,r.d,c[r.x][1],c[r.y][1])) BAD(r.z)
        if(setL(c,r.z,(One-U(c,r.x))*(One-U(c,r.y))/One,5,r.a,r.b,r.c,r.d,c[r.x][0],c[r.y][0])) BAD(r.z)
        for(int s=0;s<2;s++){ int x=s?r.y:r.x,y=s?r.x:r.y,a=s?r.d:r.a,b=s?r.c:r.b,cc=s?r.b:r.c,d=s?r.a:r.d;
          ll b1=One-U(c,y); if(b1>0) if(setL(c,x,One-cd(U(c,r.z)*One,b1),6,a,b,cc,d,c[r.z][0],c[y][0])) BAD(x)
          ll b2=One-L(c,y); if(b2>0) if(setU(c,x,One-L(c,r.z)*One/b2,7,a,b,cc,d,c[r.z][1],c[y][1])) BAD(x)
        }
      }
    }
    ll w=0; for(int v=0;v<m;v++)w+=U(c,v)-L(c,v); if(prev>=0&&prev-w<=MING)break; prev=w;
  } return false;}
P leaf(){auto p=make_shared<Node>();p->u=cu;p->l=cl;p->v=cv;return p;}
int assume(Cur&c,int v,int up,ll val){F.push_back({vars[v].first,vars[v].second,up,val,8,0,0,0,0,0,0}); c[v][up?0:1]=F.size()-1; return F.size()-1;}
ll wid(const Cur&c){ll w=0;for(int v=0;v<m;v++)w+=U(c,v)-L(c,v);return w;}
vector<int> lab; int BEST=0,NH=12; double PEN=5; void close(set<int>&s,int f); long budget; ll HG=One/64;
P refute(Cur c,int depth){
  if(dead(c))return leaf(); if(depth==0)return nullptr;
  if(BEST){ P root,*slot=&root;
    while(true){ double bs=0; int bv=-1,bsd=0; ll bc=0; int sv=-1; ll sbest=LLONG_MAX,sc0=0; ll hg=0; int hv=-1; map<pair<int,int>,array<ll,4>> hb; size_t keep=F.size(); ll w0=wid(c);
      for(int v=0;v<m;v++){ ll lo=L(c,v),hi=U(c,v); if(hi-lo<256)continue;
        for(int q=1;q<8;q++){ ll mid=lo+(hi-lo)*q/8; if(BEST!=2&&q!=4)continue; if(--budget<0)return nullptr;
          Cur l=c,r=c; int al=assume(l,v,1,mid); bool dl=dead(l); int nl=0; if(dl){set<int> s;close(s,cu);close(s,cl);nl=s.size();}
          int ar=assume(r,v,0,mid); bool dr=dead(r); int nr=0; if(dr){set<int> s;close(s,cu);close(s,cl);nr=s.size();}
          if(dl||dr){ double sc; if(dl&&dr)sc=1e18/(nl+nr+1); else sc=double(w0-wid(dl?r:l))/((dl?nl:nr)+PEN); if(sc>bs){bs=sc;bv=v;bc=mid;bsd=dl&&dr?3:dl?1:2;} }
          else if(q==4){ ll a=wid(l),b=wid(r),t=a+b+max(a,b); if(t<sbest){sbest=t;sv=v;sc0=mid;}
            if(BEST==3) for(int j=0;j<m;j++)if(j!=v){ ll u=max(U(l,j),U(r,j))+1,lw=min(L(l,j),L(r,j))-1; ll g0=U(c,j)-u,g1=lw-L(c,j); if(g0>=HG){auto&e=hb[{j,0}]; if(g0>e[0])e={g0,v,mid,u};hv=v;hg=max(hg,g0);} if(g1>=HG){auto&e=hb[{j,1}]; if(g1>e[0])e={g1,v,mid,lw};hv=v;hg=max(hg,g1);} } }
          F.resize(keep); } }
      if(bv<0&&hv>=0){
        vector<array<ll,6>> o1; for(auto&e:hb)o1.push_back({-e.second[0],e.first.first,e.first.second,e.second[1],e.second[2],e.second[3]}); sort(o1.begin(),o1.end());
        int used=0; for(auto&e:o1){ if(used>=NH)break; int hj=e[1],hs=e[2],hv=e[3]; ll hc=e[4],hw=e[5]; ll now=hs?hw-L(c,hj):U(c,hj)-hw; if(now<HG)continue;
        auto o=make_shared<Node>(); o->split=true;o->v=hj;o->c=hw; Cur x=c; int as=assume(x,hj,hs,hw);
        auto in=make_shared<Node>(); in->split=true;in->v=hv;in->c=hc; Cur l=x,r=x; in->al=assume(l,hv,1,hc); if(!dead(l))continue; in->L=leaf(); in->ar=assume(r,hv,0,hc); if(!dead(r))continue; in->R=leaf();
        int good=assume(c,hj,!hs,hw); used++;
        if(hs){o->al=as;o->ar=good;o->L=in;*slot=o;slot=&o->R;}else{o->al=good;o->ar=as;o->R=in;*slot=o;slot=&o->L;}
        if(dead(c)){*slot=leaf();return root;} }
        if(used)continue; }
      if(bv<0){ if(depth==1||sv<0)return nullptr;
        auto nd=make_shared<Node>(); nd->split=true;nd->v=sv;nd->c=sc0; Cur l=c,r=c; nd->al=assume(l,sv,1,sc0); nd->ar=assume(r,sv,0,sc0);
        nd->L=refute(l,depth-1); if(!nd->L)return nullptr; nd->R=refute(r,depth-1); if(!nd->R)return nullptr; *slot=nd; return root; }
      auto nd=make_shared<Node>(); nd->split=true;nd->v=bv;nd->c=bc; Cur l=c,r=c;
      nd->al=assume(l,bv,1,bc); if(dead(l))nd->L=leaf(); nd->ar=assume(r,bv,0,bc); if(dead(r))nd->R=leaf(); *slot=nd;
      if(nd->L&&nd->R)return root; if(nd->L){c=r;slot=&nd->R;}else{c=l;slot=&nd->L;} } }
  P root,*slot=&root; // chain of shaves
  while(true){
    bool prog=false; int best=-1;ll bs=LLONG_MAX,bc=0;
    for(int v=m-1;v>=0;v--){
      ll lo=L(c,v),hi=U(c,v); if(hi-lo<64)continue;
      for(int q=0;q<(depth>1?1:3);q++){
      ll mid=q==0?(lo+hi)/2:q==1?lo+(hi-lo)/8:hi-(hi-lo)/8;
      if(--budget<0)return nullptr;
      size_t keep=F.size(); Cur l=c,r=c; int al=assume(l,v,1,mid); bool dl=dead(l); P pl=dl?leaf():nullptr;
      int ar=assume(r,v,0,mid); bool dr=dead(r); P pr=dr?leaf():nullptr;
      if(!dl&&!dr){ ll a=wid(l),b=wid(r),s=a+b+max(a,b); if(s<bs){bs=s;best=v;bc=mid;}
        F.resize(keep);continue; }
      auto nd=make_shared<Node>(); nd->split=true;nd->v=v;nd->c=mid;nd->al=al;nd->ar=ar;nd->L=pl;nd->R=pr; *slot=nd;
      if(dl&&dr)return root;
      prog=true; if(dl){c=r;slot=&nd->R;}else{c=l;slot=&nd->L;} break; }
    }
    if(prog)continue;
    if(depth==1||best<0)return nullptr;
    auto nd=make_shared<Node>(); nd->split=true;nd->v=best;nd->c=bc; Cur l=c,r=c; nd->al=assume(l,best,1,bc); nd->ar=assume(r,best,0,bc);
    nd->L=refute(l,depth-1); if(!nd->L)return nullptr; nd->R=refute(r,depth-1); if(!nd->R)return nullptr; *slot=nd; return root;
  }}
// needed facts, dropping unused splits
void close(set<int>&s,int f){if(!f||s.count(f))return; s.insert(f); if(F[f].op!=8){close(s,F[f].r1);close(s,F[f].r2);}}
set<int> need(P&p){ set<int> s; if(!p->split){close(s,p->u);close(s,p->l);return s;}
  auto a=need(p->L); if(!a.count(p->al)){p=P(p->L);return a;} auto b=need(p->R); if(!b.count(p->ar)){p=P(p->R);return b;}
  a.insert(b.begin(),b.end()); set<int> d,o; d.insert(p->al);d.insert(p->ar); for(int f:a){ if(d.count(f)||(F[f].op!=8&&(d.count(F[f].r1)||d.count(F[f].r2))))d.insert(f); else o.insert(f);} return o;}
// step = op + 16*(a+32*(b+32*(c+32*(d+32*(r1+4096*(r2+4096*val))))))
typedef __int128 W; string str(W x){string s; if(x==0)return "0"; while(x>0){s+=char('0'+int(x%10));x/=10;} reverse(s.begin(),s.end());return s;}
vector<string> out; bool over;
 string enc(int op,int a,int b,int c,int d,int r1,int r2,ll v){ a=lab[a];b=lab[b];c=lab[c];d=lab[d]; return str(op+16*(W)(a+32*(W)(b+32*(W)(c+32*(W)(d+32*(W)(r1+4096*(W)(r2+4096*(W)v)))))));}
void emit(P p,map<int,int> pos,int cnt){ // pos: fact -> index from the bottom
  P q=p; auto s=need(q); 
  auto ref=[&](int f){ if(!f)return 0; int r=cnt-pos.at(f); if(r>=4096)over=true; return r;}; // 1 = newest
  for(int f:s) if(!pos.count(f)){ auto&x=F[f]; out.push_back(enc(x.op,x.a,x.b,x.c,x.d,ref(x.r1),ref(x.r2),0)); pos[f]=cnt++; }
  if(!p->split){ auto v=vars[p->v]; out.push_back(enc(0,v.first,v.second,0,0,ref(p->u),ref(p->l),0)); return;}
  auto v=vars[p->v]; out.push_back(enc(8,v.first,v.second,0,0,0,0,p->c));
  auto l=pos,r=pos; l[p->al]=cnt; r[p->ar]=cnt; emit(p->L,l,cnt+1); emit(p->R,r,cnt+1);}
// One attempt with a counted budget (never a clock, so the result is the same on every machine).  Keeps the shorter certificate.
const ll ths[]={One/16,One/32,One/64,One/128,One/256,One/1024,One/4096,One/32768};
vector<string> bo; bool ok; string won;
bool attempt(int best,int t,double pen,int depth,long bud,ll hull){
  BEST=best;PEN=pen;TH=ths[t];HG=hull; F.assign(1,Fact{}); budget=bud; Cur c(m,{0,0}); P p=refute(c,depth); if(!p)return false;
  need(p); out.clear();over=false; emit(p,{},0); if(over)return false;
  if(!ok||out.size()<bo.size()){bo=out;won=to_string(best)+"/"+to_string(t)+"/"+to_string(int(pen))+"/"+to_string(depth);} ok=true; return true;}
int main(){ int N; while(cin>>N){ unsigned h[32]; lab.clear(); for(int i=0;i<N;i++){cin>>h[i]; if(h[i])lab.push_back(i);} n=lab.size();
  for(int i=0;i<n;i++){g[i]=0;for(int j=0;j<n;j++)if(h[lab[i]]>>lab[j]&1)g[i]|=1u<<j;}
  vars.clear();m=0; for(int i=0;i<n;i++)for(int j=0;j<i;j++){id_[i][j]=id_[j][i]=m++;vars.push_back({i,j});}
  rules.clear(); 
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&E(a,b)){ unsigned s=g[a]&g[b];
    if(!s) for(int d=0;d<n;d++)if(d!=a&&d!=b) rules.push_back({1,a,b,0,d,id_[d][a],id_[d][b],0});
    for(int c=0;c<n;c++)if(s>>c&1&&b<c) for(int d=0;d<n;d++)if(d!=a&&d!=b&&d!=c) rules.push_back({0,a,b,c,d,id_[d][a],id_[d][b],id_[d][c]});
    if(a<b) for(int p=0;p<n;p++)if(p!=b&&E(a,p)&&!E(b,p)) for(int q=0;q<n;q++)if(q!=a&&E(b,q)&&!E(a,q)) rules.push_back({2,p,a,b,q,id_[p][b],id_[a][q],id_[p][q]});}
  bo.clear();ok=false;won="";
  // 1. no split, then bisections only
  for(int st=0;st<2&&!ok;st++) for(int t=0;t<8;t++){ if(ok&&t>5)break; if(attempt(0,t,5,st,3000,One)&&st>0)break; }
  bool easy=ok;
  // 2. the best cut at every step
  auto deep=[&](int from,int to){ for(int dep=from;dep<=to&&!ok;dep++) for(int B=1;B<=2&&!ok;B++) for(int t:{3,5}) if(attempt(B,t,5,dep,60000L<<dep,One))break; };
  deep(1,1);
  // 3. shorter ones for the easy cases
  if(easy) for(int B:{1,2}) if(bo.size()>60) attempt(B,3,5,1,20000,One);
  // 4. shorter ones for the long cases, until one is short enough
  struct Try{int B,t,pen;}; for(auto y:{Try{2,1,40},{1,4,5},{2,2,40},{1,3,5},{1,5,5},{2,4,5},{1,2,40}}) if(!ok||bo.size()>LONG_STEPS) attempt(y.B,y.t,y.pen,2,60000,One);
  // 5. the hard ones: also with bounds that hold in both halves of a split (3), and deeper
  for(int dep=1;dep<=4&&!ok;dep++) for(int t:{5,6,7,3}) if(!ok) attempt(3,t,5,dep,60000L<<dep,One/100);
  deep(2,7);
  if(!ok){cout<<"FAIL"<<endl;continue;}
  cout<<won<<' '<<bo.size(); for(auto&s:bo)cout<<' '<<s; cout<<endl; } }
