// Input graph H on bases. Edges stand for ordinary rays.
// Find disjoint triples of bases that can use a common high ray.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <array>
#include <string>
#include <algorithm>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;
using m=uint32_t;
int pc(m s){return __builtin_popcount(s);}
int lo(m s){return __builtin_ctz(s);}
m b(int x){return 1u<<x;}
#define each(x,A) for(m x##_m=(A),x;x##_m&&((x=lo(x##_m)),true);x##_m&=x##_m-1)

cosine::Test tester;
int t,h,n=26;
m H[20],R[20],H1,H2,U[8],base[21],g[32],V[32];
long long ng[8],any[8],placed[8],tested[8],ok[8],sent[8];
m candidates[32];
bool witness(m left,m forbidden){
    if(!left)return true;
    each(x,base[lo(left)]&~forbidden)
        if(witness(left&~V[x],forbidden|candidates[x]))return true;
    return false;
}
// Try all extra contacts needed to prevent the current selections.
long long nodes[8],leaves[8],cuts[8];
vector<m> moves;
void choices(m left,m chosen,m banned){
    if(!left){moves.push_back(chosen);return;}
    m v=base[lo(left)]&~banned;
    each(x,v)choices(left&~V[x],chosen|b(x),banned|g[x]);
}
using Graph=array<m,26>;
bool eliminate(Graph skip){
    ++nodes[h];
    int d[26];m room=b(26)-1;
    for(int x=0;x<26;x++){
        d[x]=pc(g[x]);
        if(d[x]>=6)room&=~b(x);
    }
    for(int i=0;i<t;i++){
        int rem=14;each(x,base[i])rem-=max(3,d[x]);
        if(rem<0)return true;
        if(!rem)each(x,base[i])if(d[x]>=3)room&=~b(x);
    }
    m possible[26]={};
    each(x,room){
        m near=b(x)|g[x];each(y,g[x])near|=g[y];
        m far=room&~near&~skip[x];
        each(y,far)if(!(g[y]&near))possible[x]|=b(y);
    }
    int best=1024;
    m choice=0;
    for(m c:moves){
        int cost=0;
        each(x,c){
            if(c&g[x]){cost=1024;break;}
            cost+=pc(c&possible[x]);
            if(cost>=best)break;
        }
        if(cost<best){
            if(cost==0)return true;
            choice=c;best=cost;
            if(cost==2)break;
        }
    }
    if(!choice){
        ++leaves[h];
        return tester.refuted(n,g,1);
    }
    auto prev=leaves[h];
    each(x,choice)each(y,choice&possible[x]&(b(x)-1)){
        g[x]|=b(y);g[y]|=b(x);
        bool covered=eliminate(skip);
        g[x]^=b(y);g[y]^=b(x);
        if(!covered)return false;
        skip[x]|=b(y);skip[y]|=b(x);
        if(leaves[h]>=prev+2){
            ++cuts[h];
            if(tester.refuted(n,g,1))return true;
            prev=leaves[h];
        }
    }
    return true;
}

void check(){
    ++placed[h];
    int i=0;
    for(int u=0;u<t;++u)base[u]=0;
    for(;i<h;i++)V[i]=U[i];
    for(int u=0;u<t;u++)each(v,H[u])if(v>u)V[i++]=b(u)|b(v);
    for(int x=0;x<i;x++)each(v,V[x])base[v]|=b(x);
    for(int v=0;v<t;v++)while(pc(base[v])<3){
        assert(i<n);
        V[i]=b(v);
        base[v]|=b(i++);
    }
    assert(i==n);
    int deg[32]={};m fixed=0;
    for(int x=0;x<n;x++){
        g[x]=0;
        each(v,V[x])g[x]|=base[v];
        g[x]^=b(x);
        deg[x]=max(3,pc(g[x]));
        if(deg[x]==6)fixed|=b(x);
    }
    for(int u=0;u<t;u++){
        int sum=0;each(x,base[u])sum+=deg[x];
        if(sum>14)return;
        if(sum==14)fixed|=base[u];
    }
    // A degree-four ordinary ray cannot have a basis with two private mates.
    for(int i=0;i<t;i++)if(pc(H[i])==1&&pc(R[i])==1){
        each(x,base[i]&fixed)if(pc(V[x])==2)return;
    }
    ++tested[h];
    for(int i=0;i<n;++i){
        candidates[i]=g[i];
        if(fixed&b(i))continue;
        m near=g[i]|b(i);each(j,g[i])near|=g[j];
        m far=(b(n)-1)&~fixed&~near;
        each(j,far)if(!(g[j]&near))candidates[i]|=b(j);
    }
    if(witness(b(t)-1,0))return;
    ++ok[h];
    moves.clear();choices(b(t)-1,0,0);
    if(eliminate(Graph{}))return;
    ++sent[h];
    cout<<"S 26 "<<t;
    for(int u=0;u<t;u++){
        char sep=' ';
        each(x,base[u])cout<<sep<<x,sep=',';
    }
    cout<<'\n';
}
void gen(m available,int j){
    if(j==h){check();return;}
    if(pc(available)<3*(h-j)||pc(available&H2)<2*(h-j))return;
    m far[20];
    each(u,available){
        m near=b(u)|R[u];
        each(v,R[u])near|=R[v];
        m avoid=near;
        each(v,near)avoid|=R[v];
        far[u]=available&~avoid;
    }
    while(pc(available)>=3*(h-j)){
        int u=lo(available);
        available^=b(u);
        each(v,far[u]&available){
            if(H1&b(u)&&H1&b(v))continue;
            m last=available&far[u]&far[v]&~(b(v+1)-1);
            if(H1&(b(u)|b(v)))last&=H2;
            each(w,last){
                m z=b(u)|b(v)|b(w);
                U[j]=z;
                each(i,z)R[i]|=z^b(i);
                gen(available&~z,j+1);
                each(i,z)R[i]^=z^b(i);
            }
        }
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    string s;
    while(cin>>s){
        t=s[0]-63;assert(t>=15&&t<=19);
        int e=0,k=0;H1=H2=0;
        fill(H,H+t,0);
        for(int i=0;i<t;i++)for(int j=0;j<i;j++,k++)
          if((s[1+k/6]-63)>>(5-k%6)&1)H[i]|=b(j),H[j]|=b(i),++e;
        int d=3*t-n-e;
        if(d%2)continue;
        h=d/2;
        if(h<1||h>6||3*h>t||2*e<5*h||3*t>52+h)continue;
        ++ng[h];
        for(int i=0;i<t;i++){
            R[i]=H[i];if(pc(H[i])==1)H1|=b(i);if(pc(H[i])==2)H2|=b(i);
        }
        if(pc(H2)<2*h||pc(H1|H2)<3*h)continue;
        ++any[h];
        gen(H1|H2,0);
    }
    for(int i=1;i<=6;i++)if(ng[i])cerr<<t<<" "<<i<<" "<<ng[i]<<" "<<any[i]<<" "<<placed[i]<<" "<<tested[i]<<" "<<ok[i]<<" "<<sent[i]<<" "<<nodes[i]<<" "<<leaves[i]<<" "<<cuts[i]<<endl;
}
