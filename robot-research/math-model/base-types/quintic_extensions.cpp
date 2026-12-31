// 056ao4. Read a fixed old configuration and all outside graph types.
#include <algorithm>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using m=unsigned;
constexpr m bit(int i){return m(1)<<i;}
#define each(i,S) for(m _##i=(S);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
using B=bitset<631>;
B all,old[26],take[195],leave[195];
int n; m o[26],s[195],exclude0[195],anchor[195];
bool DD[195][195]{};
long long trials[6],nodes[6],checks[6],leftover[6],failure[6];

// Support IDs 0..25 denote singleton supports, 26..193 denote the
// 168 known common normals. ID 194 means empty or still unassigned.
void init(){
 for(m& a:o)cin>>a;
 all.set();
 for(B& x:old)x.reset();
 for(int i=0;i<631;++i){
    m a;cin>>a;
    each(k,a)old[k].set(i);
 }
 int size,edges;
 cin>>size>>edges;
 assert(size==168);
 for(int i=0;i<26;++i){s[i]=bit(i);anchor[i]=0;}
 for(int i=26;i<194;++i)cin>>s[i]>>anchor[i];
 for(int i=0;i<195;++i){
    take[i]=all;leave[i]=all;exclude0[i]=0;
    each(k,s[i]){take[i]&=~old[k];exclude0[i]|=o[k];}
    if(anchor[i]){
       leave[i].reset();
       each(k,anchor[i])leave[i]|=old[k];
    }
    for(int j=0;j<195;++j)DD[i][j]=false;
 }
 for(int i=0;i<edges;++i){
    int u,v;cin>>u>>v;u+=26;v+=26;
    DD[u][v]=DD[v][u]=true;
 }
}
// g is the outside graph, mix is its subset of edges lying on a
// basis with an old ray. req flags compulsory old-pair completions.
struct Task{
 m g[5],mix[5],req;
 int kind[5],id[5]{};
 vector<m> valid;
 vector<int> order,options[5];
 // Allow only outside selections avoiding all still unknown supports.
 // An unassigned vertex at this stage can have only one old neighbour
 // and has no incident mixed edge. It can safely be given value zero.
 bool colour(m done){
    ++checks[n];
    for(m mask:valid)if(!(mask&~done)){
       B ok=all;
       for(int i=0;i<n;++i)ok&=mask&bit(i)?take[id[i]]:leave[id[i]];
       if(ok.none())continue;
       for(int i=0;i<n;++i)if(!(mask&bit(i)))each(j,mix[i]&(bit(i)-1)&~mask){
          m p=s[id[i]]&s[id[j]];
          assert(has_single_bit(p));
          ok&=old[countr_zero(p)];
       }
       if(ok.any())return true;
    }
    return false;
 }
 void rec(int k,m done){
    ++nodes[n];
    if(k==(int)order.size()||(kind[order[k]]==1&&!mix[order[k]])){
       if(colour(done))return;
       if(k==(int)order.size()){
          if(++failure[n]<10){
             cerr<<"fail "<<n;
             for(int i=0;i<n;++i)cerr<<" "<<id[i]<<","<<g[i]<<","<<mix[i];
             cerr<<endl;
          }
          return;
       }
    }
    int i=order[k];bool mixed=kind[i]==1&&(mix[i]&done);
    auto test=[&](int a){
       ++trials[n];
       each(j,done){
          int b=id[j];
          if(kind[i]==2&&kind[j]==2&&(a==b||DD[a][b]!=bool(g[i]&bit(j))))return;
          if(g[i]&bit(j)){
             // Old neighbours of adjacent outside vertices cannot be
             // perpendicular, and can coincide only on a mixed edge.
             if(exclude0[a]&s[b])return;
             if(bool(s[a]&s[b])!=bool(mix[i]&bit(j)))return;
          }
          if(g[i]&g[j]&&s[a]&s[b])return;
       }
       id[i]=a;rec(k+1,done|bit(i));id[i]=194;
    };
    // A singleton support at an endpoint of a mixed edge must be
    // one of the opposite endpoint's old neighbours.
    if(mixed){
       int j=countr_zero(mix[i]&done);
       each(a,s[id[j]])test(a);
    }else for(int a:options[i])test(a);
 }
 void run(){
    ++leftover[n];
    for(int i=0;i<n;++i)cin>>g[i];
    for(int i=0;i<n;++i)cin>>mix[i];
    cin>>req;
    m done=0;
    for(int i=0;i<n;++i){
       cin>>kind[i];id[i]=194;
       if(!kind[i]){done|=bit(i);continue;}
       order.push_back(i);
       if(kind[i]==2){
          for(int a=26;a<194;++a){
             if(popcount(g[i])+popcount(s[a])<3||popcount(s[a])<popcount(mix[i]))continue;
             if(req&bit(i)&&!anchor[a])continue;
             options[i].push_back(a);
          }
       }else for(int a=0;a<26;++a)options[i].push_back(a);
    }
    sort(order.begin(),order.end(),[&](int a,int b){
       auto key=[&](int i)->int{
          return 10000*kind[i]+500*!!mix[i]-int(options[i].size());
       };
       return key(a)!=key(b)?key(a)>key(b):a<b;
    });
    for(m a=0;a<bit(n);++a){
       bool ok=true;
       each(i,a)if(g[i]&a)ok=false;
       for(int i=0;i<n;++i)each(j,g[i]&(bit(i)-1))if(g[i]&g[j])
          if(!(a&(bit(i)|bit(j)|(g[i]&g[j]))))ok=false;
       if(ok)valid.push_back(a);
    }
    rec(0,done);
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 while(cin>>n&&n)Task().run();
 for(int j=1;j<=5;++j){
    cout<<j<<" "<<leftover[j]<<" "<<trials[j]<<" "<<nodes[j]<<" "<<checks[j]<<" "<<failure[j]<<endl;
    assert(!failure[j]);
 }
 assert(n==0);
}
