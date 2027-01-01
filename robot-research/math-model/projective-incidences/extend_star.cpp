// Extend a square-free graph by a vertex of maximum degree and its neighbours.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
using Mask=unsigned;
using Graph=array<Mask,25>;
int first(Mask x){return countr_zero(x);}
Mask bit(int i){return 1u<<i;}
#include "../large-stars/real_path_signs.hpp"
int n,m,d,r,deg;
long long inputs,qualified,patterns,nodes,full,passes;
bool readgraph(string s,Graph &g){
    if(s.empty())return false;
    assert(s[0]-63==r);
    g={};
    int k=0;
    for(int i=1;i<r;i++)for(int j=0;j<i;j++,k++){
       if((s[1+k/6]-63)>>(5-k%6)&1){g[i]|=bit(j);g[j]|=bit(i);}
    }
    assert(1+(k+5)/6==(int)s.size());
    return true;
}
void emit(Graph &g){
  cout<<char(n+63);
  int k=0,val=0;
  for(int i=1;i<n;i++)for(int j=0;j<i;j++){
     val=2*val+int(bool(g[i]&bit(j)));
     if(++k==6){cout<<char(63+val);k=val=0;}
  }
  if(k)cout<<char(63+(val<<(6-k)));
  cout<<endl;
}
struct Extend{
 Graph g,shared;
 int a,lo[25],hi[25],count[25]{},D[25];
 // Each vertex of H receives at most one label. Labels in a pair
 // have consecutive numbers (2j,2j+1) below 2a.
 Mask group[25]{};
 Mask need;
 void assign(Mask todo,int open,int lastpair,int lastfree){
    ++nodes;
    if(!todo){
       if(open)return;
       int check=0;
       for(int i=0;i<n;++i){
         int x=popcount(g[i]);
         assert(deg<=x&&x<=d);
         check+=x;
         for(int j=0;j<i;++j)assert(popcount(g[i]&g[j])<=1);
       }
       assert(check==2*m);++full;
       if(Linear().reduce(g,n)){
          passes++;emit(g);
       }
       return;
    }
    int w=popcount(todo);
    if(open>w||popcount(todo&need)>open)return;
    Mask due=0;
    int total=0,space=0;
    for(int i=0;i<d;i++){
       total+=max(0,lo[i]-count[i]);
       space+=hi[i]-count[i];
       if(count[i]<hi[i]){
          due|=bit(i);
       }
    }
    if(total>open||space<open)return;
    // Choose the next vertex by all its legal options, including unused
    // labels. Apply symmetries only after making this choice.
    int which=-1,score=10000;
    Mask best=0;
    bool drop=false;
    for(Mask z=todo;z;z&=z-1){
        int v=first(z);
        bool skip=!(need&bit(v))&&w>open;
        Mask choices=0;
        if(open&&D[v]<d&&((need&bit(v))||popcount(todo&need)<open)){
           for(Mask q=due;q;q&=q-1){
             int i=first(q);
             if((group[i]&shared[v])||(i<2*a&&(group[i^1]&g[v])))continue;
             if(total==open&&count[i]>=lo[i])continue;
             choices|=bit(i);
           }
        }
        int sz=popcount(choices)+skip;
        if(!sz)return;
        int cost=32*sz-popcount(shared[v]&todo);
        if(cost<score){score=cost;which=v;best=choices;drop=skip;}
    }
    int v=which;
    todo^=bit(v);
    if(drop)assign(todo,open,lastpair,lastfree);
    for(Mask q=best;q;q&=q-1){
       int i=first(q);
       // First use of a matched pair is at its even label.
       if(i<2*a){
          if(i%2==0&&i>lastpair+2)continue;
          if(i%2==1&&!group[i-1])continue;
       }else if(i>lastfree+1)continue;
       group[i]|=bit(v);++count[i];
       g[v]|=bit(r+i);g[r+i]|=bit(v);
       int next=lastpair;
       if(i<2*a&&i==lastpair+2)next=i;
       assign(todo,open-1,next,i<2*a?lastfree:max(i,lastfree));
       g[v]^=bit(r+i);g[r+i]^=bit(v);
       --count[i];group[i]^=bit(v);
    }
 }
 void solve(){
    int e=0;
    need=0;
    int marked=0;
    for(int i=0;i<r;i++){
       D[i]=popcount(g[i]);
       if(D[i]<deg-1||D[i]>d)return;
       if(D[i]==deg-1)need|=bit(i);
       if(D[i]==d)marked++;
       // Forbid reuse of a label among vertices at distance two.
       e+=D[i];shared[i]=0;
       for(Mask q=g[i];q;q&=q-1)shared[i]|=g[first(q)];
    }
    e/=2;
    // In the largest input bucket, first test the induced subgraph.
    if(r==17 && !Linear().reduce(g,r))return;
    ++qualified;
    for(int i=0;i<d;i++){
        g[n-1]|=bit(r+i);g[r+i]=bit(n-1);
    }
    for(a=0;a<=d/2;a++){
        if(a){g[r+2*a-2]|=bit(r+2*a-1);g[r+2*a-1]|=bit(r+2*a-2);}
        int b=m-e-d-a;
        if(b<popcount(need)||b>r-marked)continue;
        if(b<d*(deg-1)-2*a||b>d*(d-1)-2*a)continue;
        for(int i=0;i<d;i++){
           lo[i]=deg-1-(i<2*a);
           hi[i]=d-1-(i<2*a);
        }
        ++patterns;
        assign(bit(r)-1,b,-2,2*a-1);
    }
 }
};
int main(int argc,char**argv){
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  assert(argc==5);
  n=stoi(argv[1]);m=stoi(argv[2]);d=stoi(argv[3]);deg=stoi(argv[4]);r=n-d-1;
  assert(3<=deg && deg<=d && n<=25 && 1<=r);
  string s;
  while(cin>>s){
     Extend x{};
     ++inputs;
     if(!readgraph(s,x.g))return 1;
     x.solve();
     if(inputs%1000000==0)cerr<<"progress "<<inputs<<" "<<qualified<<" "<<patterns<<" "<<nodes<<" "<<full<<" "<<passes<<endl;
  }
  assert(cin.eof()&&cout.good());
  cerr<<n<<" "<<m<<" "<<d<<" "<<deg<<" "<<inputs<<" "<<qualified<<" "<<patterns<<" "<<nodes<<" "<<full<<" "<<passes<<endl;
}
