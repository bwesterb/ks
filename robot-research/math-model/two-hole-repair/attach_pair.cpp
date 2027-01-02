// Attach the five marked slots to two choices meeting four other bases.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;
using Mask=unsigned;
using Graph=array<Mask,31>;
int first(Mask x){return countr_zero(x);}
Mask bit(int i){return 1u<<i;}
#include "signs31.hpp"
static cosine::Test ct;

struct Pattern {
    int a,kind;
    Mask x,y,pair[4];
    int mark[5];
};
vector<Pattern> patterns[22];
struct Stats {
    long long roots=0,graphs=0,sign=0,robust=0,interval=0,unresolved=0;
};
Stats stats[22][4];
int h,n,id,lists,t;
Graph g,core,paired,hits;
Mask marked[5],base[13],active;
int sizeB;

bool triangle(Mask s){
    if(popcount(s)!=3)return false;
    assert(sizeB<13);
    for(Mask a=s;a;a&=a-1){
        int i=first(a);
        Mask k=s^bit(i);
        if(k & paired[i])return false;
        g[i]|=k;paired[i]|=k;hits[i]|=bit(sizeB);
    }
    active|=s;
    base[sizeB++]=s;
    return true;
}

bool shape(const Pattern& p){
    g=core;paired={};hits={};
    sizeB=0;active=0;
    for(int i=0;i<h;i++)for(Mask u=g[i]&(bit(i)-1);u;u&=u-1){
        int j=first(u);
        Mask r=g[i]&g[j]&(bit(j)-1);
        if(r&&!triangle(r|bit(i)|bit(j)))return false;
    }
    assert(sizeB==t);
    for(int i=0;i<5;i++){
        Mask s=marked[i]|bit(h+p.mark[i]);
        if(popcount(marked[i])==1){
            assert(i+1<5&&marked[i]==marked[i+1]);
            s|=bit(h+p.mark[++i]);
        }
        if(!triangle(s))return false;
    }
    assert(sizeB==9);
    for(int i=0;i<4;i++){
        if(!triangle((p.pair[i]<<h)|bit(h+8+(i>=p.a))))return false;
    }
    for(int j=0;j<2;j++){
        Mask m=(j?p.y:p.x)<<h;
        g[h+8+j]|=m;
        for(Mask z=m;z;z&=z-1)g[first(z)]|=bit(h+8+j);
    }
    assert(popcount(active)<=30&&sizeB==13);
    for(int i=0;i<n;i++){
        Mask seen=0;
        for(Mask m=g[i];m;m&=m-1){
            int j=first(m);
            if(seen & g[j] & ~bit(i))return false;
            seen|=g[j];
            if(j<i&&bool(g[i]&g[j])!=bool(paired[i]&bit(j)))return false;
        }
    }
    return true;
}


bool wins(const Graph& conflicts,Mask required,Mask available){
    if(!required)return true;
    int k=4;
    Mask opts=0;
    for(Mask u=required;u;u&=u-1){
        Mask b=base[first(u)]&available;
        int r=popcount(b);
        if(!r)return false;
        if(r<k)k=r,opts=b;
    }
    for(Mask s=opts;s;s&=s-1){
        int i=first(s);
        if(wins(conflicts,required&~hits[i],available&~conflicts[i]))return true;
    }
    return false;
}

bool robust(){
    // Forbid every still possible contact at once. The old graph and the
    // neighbours of each prescribed choice are already known exactly.
    auto conflicts=g;
    for(int i=h;i<h+8;i++)if(active&bit(i)){
        Mask m=active&(bit(i)-1)&~g[i];
        for(Mask s=g[i];s&&m;s&=s-1){
            int u=first(s);
            m&=~g[u];
            for(Mask v=g[u];v&&m;v&=v-1)m&=~g[first(v)];
        }
        conflicts[i]|=m;
        for(Mask s=m;s;s&=s-1)conflicts[first(s)]|=bit(i);
    }
    return wins(conflicts,bit(13)-1,active);
}

void run(){
    n=h+10;core={};
    cin>>id>>lists>>t;
    for(int i=0;i<h;i++)cin>>core[i];
    for(auto& m:marked)cin>>m;
    assert(cin&&patterns[h].size()&&t>=4&&t<=6);
    for(auto& p:patterns[h]){
        auto& s=stats[h][p.kind];
        ++s.roots;
        if(!shape(p))continue;
        ++s.graphs;
        if(!Linear().reduce(g,n))continue;
        ++s.sign;
        if(robust()){++s.robust;continue;}
        if(ct.refuted(n,g.data(),4)){++s.interval;continue;}
        {
            ++s.unresolved;
            cout<<h<<" "<<id<<" "<<lists<<" "<<p.kind<<" "<<p.a;
            for(int i:p.mark)cout<<" "<<i;
            for(int i=0;i<n;i++)cout<<" "<<g[i];
            cout<<endl;
        }
    }
}

int main(){
    char key;
    while(cin>>key>>h){
        assert(h==20||h==21);
        if(key=='P'){
            Pattern p;
            cin>>p.a>>p.kind>>p.x>>p.y;
            for(auto& m:p.pair)cin>>m;
            for(auto& m:p.mark)cin>>m;
            assert(cin);
            patterns[h].push_back(p);
        }else{
            assert(key=='H');
            run();
        }
    }
    for(h=20;h<=21;h++)for(int k=0;k<4;k++){
        auto &s=stats[h][k];
        if(s.roots)cerr<<h<<" "<<k<<" "<<s.roots<<" "<<s.graphs<<" "<<s.sign<<" "<<s.robust<<" "<<s.interval<<" "<<s.unresolved<<endl;
    }
}
