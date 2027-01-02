// 107zt. All weights one, total 23. Input graph6 of the non-neighbours.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;
using Mask=unsigned;
using Graph=array<Mask,25>;
int first(Mask x){return countr_zero(x);}
Mask bit(int i){return 1u<<i;}
#include "large-stars/real_path_signs.hpp"

int n,d;                             // H order and degree at X = 22
Graph g;
Mask all, used, must, squareForbid[25];
int edges;                            // edges in H
long long inputs, qualified, nodes, full, passes, ready;
bool triangle;                        // one paired label group at X
Mask inTriangle;
vector<Mask> sets[3];                 // paired, single, independent single
Mask pick[6];
struct Family{Mask vertices; int count;};
Family fam[6][32];
int len[6];

bool independent(Mask x,int t){
    if(t==0)return true;
    while(popcount(x)>=t){
        int i=first(x);
        x&=x-1;
        if(independent(x&~g[i],t-1))return true;
    }
    return false;
}

bool add(int i,Mask part){
    int &count=len[i+1];
    count=0;
    for(int j=0;j<len[i];j++){
        auto v=fam[i][j];
        fam[i+1][count++]=v;
        if(i==1&&triangle&&v.count)continue;
        v.vertices&=~part;
        ++v.count;
        if(v.count>1&&independent(v.vertices,8-v.count))return false;
        fam[i+1][count++]=v;
    }
    return true;
}

void verify(){
    int m=edges+d+int(triangle);
    auto h=g;
    for(int i=0;i<d;i++){
        h[n+i]=bit(22)|pick[i];h[22]|=bit(n+i);
        if(triangle&&i<2)h[n+i]|=bit(n+1-i);
        for(Mask x=pick[i];x;x&=x-1)h[first(x)]|=bit(n+i);
        m+=popcount(pick[i]);
    }
    if(m>51)return;
    ++full;
    if(!Linear().reduce(h,23))return;
    ++passes;
    static cosine::Test ct;
    if(ct.refuted(23,h.data(),16))return;
    ++ready;
    for(int i=0;i<23;i++)cout<<h[i]<<(i==22?'\n':' ');
}

void search(int i,Mask left,Mask cover){
    ++nodes;
    if(i==d){
        if(!cover)verify();
        return;
    }
    bool paired=triangle&&i<2;
    int lower=3*(d-1-i)-int(triangle&&i==0);
    int upper=(triangle?d-1:3)*(d-1-i)-int(triangle&&i==0)*(d-3);
    int hi=popcount(left)-lower;
    if(popcount(cover)>upper+(paired?2:d-1))return;
    Mask prev=i&&(!triangle||i!=2)?pick[i-1]:0;
    Mask allow=left;
    if(triangle&&i==1)for(Mask s=pick[0];s;s&=s-1)allow&=~g[first(s)];
    auto &pool=sets[paired?0:(d==4&&!triangle?2:1)];
    for(auto it=upper_bound(pool.begin(),pool.end(),prev);
        it!=pool.end()&&*it<=allow;it++){
        Mask s=*it;
        if((s&~allow)||popcount(s)>hi||popcount(cover&~s)>upper)continue;
        if(!triangle&&popcount(s)!=3)continue;
        if(!add(i,s))continue;
        pick[i]=s;
        search(i+1,left^s,cover&~s);
    }
}

// One label meets a set with pairwise disjoint neighbourhoods in H.
// An edge in the set consumes the one triangle of the label and its ends.
void makeSets(Mask left,Mask group,int size,int pairs){
    if(size==2&&!pairs)sets[0].push_back(group);
    if(size>=3){
       sets[1].push_back(group);
       if(!pairs)sets[2].push_back(group);
    }
    if(size==d-1)return;
    while(left){
        int v=first(left);left&=left-1;
        Mask edge=g[v]&group;
        if(edge&&(pairs||((edge|bit(v))&inTriangle)))continue;
        makeSets(left&~squareForbid[v],group|bit(v),size+1,pairs+bool(edge));
    }
}

void solve(){
    if(independent(all,7))return;
    must=0; used=0; inTriangle=0;edges=0;
    for(int v=0;v<n;v++){
        int deg=popcount(g[v]);
        if(deg<3||deg>d)return;
        if(deg==3)must|=bit(v);
        if(deg==d)used|=bit(v);
        edges+=deg;
        int c=0;
        squareForbid[v]=0;
        for(Mask s=g[v];s;s&=s-1){
            auto a=g[first(s)];
            squareForbid[v]|=a;
            c+=bool(g[v]&a);
        }
        if(c>2)return;
        if(c)inTriangle|=bit(v);
    }
    edges/=2;
    if(!Linear().reduce(g,n))return;
    ++qualified;
    for(auto&pool:sets)pool.clear();
    makeSets(all&~used,0,0,0);
    for(auto&pool:sets)sort(pool.begin(),pool.end());
    len[0]=1;fam[0][0]={all,0};
    for(int a:{0,1}){
        triangle=a;
        if(d==4&&!triangle&&inTriangle)continue;
        int minAttach=3*d-2*a;
        int maxAttach=triangle?(d-1)*(d-2)+4:3*d;
        if(popcount(must)>maxAttach||n-popcount(used)<minAttach)continue;
        if(edges+d+a+minAttach>51)continue;
        search(0,all&~used,must);
    }
}

int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc==2);n=stoi(argv[1]);assert(n==17||n==18);
    d=22-n;all=bit(n)-1;
    for(string s;cin>>s;){
        assert(s[0]-63==n);
        g={};
        int k=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++,k++){
            if((s[1+k/6]-63)>>(5-k%6)&1){g[i]|=bit(j);g[j]|=bit(i);}
        }
        ++inputs;
        solve();
        if(inputs%10000000==0)cerr<<"progress "<<inputs<<" "<<qualified<<" "
            <<nodes<<" "<<full<<" "<<passes<<" "<<ready<<endl;
    }
    assert(cin.eof()&&cout.good());
    cerr<<n<<" "<<inputs<<" "<<qualified<<" "<<nodes<<" "<<full
        <<" "<<passes<<" "<<ready<<endl;
}
