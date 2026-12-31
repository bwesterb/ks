// 057zo. Both directions absent, eleven rays outside their planes.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B=uint32_t;
constexpr B bit(int i){return B(1)<<i;}
int low(B t){return countr_zero(t);}
constexpr int n=11;
constexpr B F=bit(n)-1;
B g[n],inside;
vector<B>tri,edges;
int t,id;
long long trials=0,passed=0;
long long allocations=0,models=0,winners=0;

#include "external_contacts.hpp"
void probe(B s,B x,B y,B h,int R){
    Planner a,b;
    a.prepare(s,x,h,8-bool(h));
    if(a.good.empty())return;
    b.prepare(s,y,h,8-bool(h));
    if(b.good.empty())return;
    ++winners;
    models+=a.good.size()*b.good.size();
    for(auto& u:a.good)for(auto& v:b.good)joint(s,h,u,v,R);
}
void trial(B s,B x,B y,B h,int R){
    ++trials;

    if(h){
        for(B f=edges[low(h)];f;f&=f-1)if(popcount(g[low(f)])<2)return;
    }
    int r[n]{};
    for(auto b:tri)for(B f=b;f;f&=f-1)r[low(f)]++;
    for(B f=x|y|h;f;f&=f-1)
        for(B a=edges[low(f)];a;a&=a-1)r[low(a)]++;
    for(B f=s;f;f&=f-1)r[low(f)]++;
    for(int i=0;i<n;i++)if(r[i]>(min(4,R-9)))return;
    ++passed;
    probe(s,x,y,h,R);
}
// Edge marks are X, Y, h, or absent. ux,uy track the endpoints
// of their two respective matchings, including any h pair in both.
void solve(int i,B s,B x,B y,B h,B ux,B uy,int a,int b,int e,int R){
    if(!(a||b||e)){
        if((inside|s|ux|uy)==F)trial(s,x,y,h,R);
        return;
    }
    if(int(edges.size())-i<a+b+e)return;
    B v=edges[i];int j=i+1;
    solve(j,s,x,y,h,ux,uy,a,b,e,R);
    if(v&s)return;
    if(a&&!(ux&v))solve(j,s,x|bit(i),y,h,ux|v,uy,a-1,b,e,R);
    if(b&&!(uy&v))solve(j,s,x,y|bit(i),h,ux,uy|v,a,b-1,e,R);
    if(e&&!((ux|uy)&v))solve(j,s,x,y,bit(i),ux|v,uy|v,a,b,e-1,R);
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    while(cin>>g[0]){
        ++id;for(int i=1;i<n;i++)cin>>g[i];assert(cin);
        tri.clear();inside=0;edges.clear();
        for(B a=F;a;a&=a-1){
            int i=low(a);
            for(B b=g[i]&(a&(a-1));b;b&=b-1){
                int j=low(b);
                B c=g[i]&g[j];
                if(!c)edges.push_back(bit(i)|bit(j));
                else if(low(c)>j){B t=c|bit(i)|bit(j);tri.push_back(t);inside|=t;}
            }
        }
        t=tri.size();
        // mx,my count blocks as in 057zn. z counts singletons.
        for(int e=0;e<=1;e++)for(int mx=3;mx<=4-e;mx++)for(int my=mx;my<=4-e;my++){
            for(int z=0;z<=n;z++){
                int a=n-z-e-mx,b=n-z-e-my;
                if(a<0||b<0||2*a+2*e+z>n||t+b<4-e||int(edges.size())<a+b+e)continue;
                int R=t+z+a+b+e;
                if(R<11)continue;
                for(B s=0;s<=F;s++){
                    if(popcount(s)!=z)continue;
                    bool good=true;
                    for(B v:g)if(popcount(v&s)>2)good=false;
                    for(B b:tri)if((b&s)==b)good=false;
                    if(!good)continue;
                    solve(0,s,0,0,0,0,0,a,b,e,R);
                }
            }
        }
    }
    assert(cin.eof()&&id==20112);
    cerr<<"graphs "<<id<<" markings "<<trials<<" retained "<<passed
        <<" side assignments "<<allocations<<" both "<<winners
        <<" combinations "<<models<<" h choices "<<starts
        <<" graphs "<<graphs<<" nodes "<<visits<<" unresolved "<<checked<<"\n";
    return checked?2:0;
}
