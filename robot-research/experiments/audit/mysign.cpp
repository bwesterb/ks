// independent re-implementation of the sign (Binet-Cauchy) test; own encoding, no gauge except: one k variable fixed (mirror image).
#include <cadical.hpp>
#include <bits/stdc++.h>
using namespace std;
int n;vector<vector<char>>A;CaDiCaL::Solver*S;int nv;const int TT=1;// var 1 = true
typedef pair<int,int>Z;// (ge0, le0)
map<pair<int,int>,Z>sv;map<array<int,4>,Z>pr;map<pair<int,int>,int>xo;map<array<int,3>,int>kv;
int nw(){return ++nv;}
void cl(initializer_list<int>l){for(int x:l)if(x==TT)return;for(int x:l)if(x!=-TT)S->add(x);S->add(0);}
Z s(int u,int v){if(u==v)return{TT,-TT};if(A[u][v])return{TT,TT};if(u>v)swap(u,v);auto&z=sv[{u,v}];if(!z.first){z={nw(),nw()};cl({z.first,z.second});}return z;}
Z mul(Z x,Z y){Z r={nw(),nw()};cl({-x.first,-y.first,r.first});cl({-x.second,-y.second,r.first});cl({-x.first,-y.second,r.second});cl({-x.second,-y.first,r.second});
 cl({-r.second,x.second,y.second});cl({-r.second,x.first,y.first});cl({-r.first,x.second,y.first});cl({-r.first,x.first,y.second});return r;}
Z mulc(int a,int b,int c,int d){if(a>b)swap(a,b);if(c>d)swap(c,d);if(make_pair(a,b)>make_pair(c,d)){swap(a,c);swap(b,d);}auto it=pr.find({a,b,c,d});if(it!=pr.end())return it->second;Z z=mul(s(a,b),s(c,d));pr[{a,b,c,d}]=z;return z;}
struct Pt{int a,b,p;};
int k(const Pt&x){int&v=kv[{x.a,x.b,x.p}];if(!v)v=nw();return v;}
int xr(int x,int y){if(x==y)return TT;if(x>y)swap(x,y);int&e=xo[{x,y}];if(!e){e=nw();cl({-x,-y,e});cl({x,y,e});cl({-x,y,-e});cl({x,-y,-e});}return e;}
void inst(const Pt&x,const Pt&y){int e=xr(k(x),k(y));Z t1=mul(s(x.p,y.p),Z(e,-e));Z q=mulc(x.a,y.a,x.b,y.b);Z t2(q.second,q.first);Z t3=mulc(x.a,y.b,x.b,y.a);Z t[3]={t1,t2,t3};
 for(int i=0;i<3;i++){int j=(i+1)%3,l=(i+2)%3;cl({-t[i].first,-t[j].first,t[l].second});cl({-t[i].second,-t[j].second,t[l].first});}}
int val(int l){return l==TT?1:l==-TT?0:S->val(l)>0;}
int main(){string str;int idx=0,un=0;while(getline(cin,str)){if(str.empty())continue;if(str.substr(0,5)=="CAND ")str=str.substr(5);idx++;vector<pair<int,int>>E;
 if(isdigit(str[0])&&str.find('-')!=string::npos){istringstream i(str);int m;i>>n>>m;string t;while(i>>t){int a,b;if(sscanf(t.c_str(),"%d-%d",&a,&b)==2)E.push_back({a,b});}}
 else{n=str[0]-63;int q=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,q++)if((str[1+q/6]-63)>>(5-q%6)&1)E.push_back({i,j});}
 A.assign(n,vector<char>(n,0));for(auto&e:E)A[e.first][e.second]=A[e.second][e.first]=1;
 CaDiCaL::Solver sol;S=&sol;sol.set("quiet",1);nv=1;sol.add(1);sol.add(0);sv.clear();pr.clear();xo.clear();kv.clear();
 vector<Pt>L;for(int p=0;p<n;p++)for(int a=0;a<n;a++)if(A[a][p])for(int b=a+1;b<n;b++)if(A[b][p])L.push_back({a,b,p});
 for(auto&x:L)k(x);if(L.size())cl({k(L[0])});for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)s(u,v);
 // sign normalisation of vectors along a spanning forest is optional; use vertex 0: <x0,xv> >= 0
 for(int v=1;v<n;v++)cl({s(0,v).first});
 int r,rounds=0;for(;;){r=sol.solve();rounds++;if(r!=10)break;vector<vector<int>>V(n,vector<int>(n,0));for(int u=0;u<n;u++)for(int v=0;v<n;v++){Z z=s(u,v);V[u][v]=val(z.first)-val(z.second);}
  vector<int>K;for(auto&x:L)K.push_back(val(k(x))?1:-1);vector<pair<int,int>>bad;for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++){auto&x=L[i];auto&y=L[j];int a=V[x.p][y.p]*K[i]*K[j],b=-V[x.a][y.a]*V[x.b][y.b],c=V[x.a][y.b]*V[x.b][y.a];bool P=a>0||b>0||c>0,N=a<0||b<0||c<0;if(P!=N)bad.push_back({i,j});}
  if(bad.empty())break;for(auto&q:bad)inst(L[q.first],L[q.second]);}
 un+=r==20;printf("%s %d rounds=%d\n",r==20?"UNSAT":"SAT",idx,rounds);fflush(stdout);}fprintf(stderr,"graphs %d refuted %d\n",idx,un);}
