// Two full contexts and seven binary contexts. See 056am.
#ifdef NDEBUG
#error Enable assertions
#endif
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace {
using namespace std;
using Mask = unsigned;
using Wide = uint64_t;
constexpr int B=7,N=6+B,K=N+B,X=K+B;
constexpr Mask All=511;
constexpr Mask bit(int i){return Mask(1)<<i;}
int pop(Mask& m){
    int j=countr_zero(m);
    m&=m-1;
    return j;
}

// Slots 0..5 in the full contexts, 6..12 long, 13..19 short.
// Cells are the 3 x 3 possible choices of a full slot in each.
Mask reach[N], parent[N], adj[K];
long long visited[N+1], calls, tested[2], residual, boxes;
int thin;  // number of short options with just one blocker

// For the interval test add a normal per binary pair and x.
// Labels of coincident rays are allowed.
struct Geometry {
    using Box=cosine::Box;
    static constexpr int One=cosine::One;
    using Triple=array<int,3>;
    vector<Triple> sums, products;
    vector<array<int,2>> pairs;
    int steps;

    void build(Box& b){
        using cosine::number;
        Mask g[X+1]{};
        copy_n(adj,K,g);
        for(int i=6;i<N;i++){
            int h=i+2*B;
            g[h]=bit(i)|bit(i+B)|bit(X);
            g[i]|=bit(h);
            g[i+B]|=bit(h);
            g[X]|=bit(h);
        }
        sums.clear(); pairs.clear(); products.clear();
        for(int i=0;i<=X;i++)for(int j=0;j<i;j++){
            assert(bool(g[i]&bit(j))==bool(g[j]&bit(i)));
            bool edge=g[i]&bit(j);
            b[number(i,j)]={0,edge?0:One};
            if(!edge)continue;
            Mask u=g[i]&g[j];
            if(!u)for(int k=0;k<=X;k++)if(k!=i&&k!=j)
                pairs.push_back({number(k,i),number(k,j)});
            for(Mask t=u&(bit(j)-1);t;){
                int k=pop(t);
                for(int v=0;v<=X;v++)if(v!=i&&v!=j&&v!=k)
                    sums.push_back({number(v,i),number(v,j),number(v,k)});
            }
            for(Mask t=g[i]&~g[j]&~bit(j);t;){
                int k=pop(t);
                for(Mask q=g[j]&~g[i]&~bit(i);q;){
                    int v=pop(q);
                    products.push_back({number(k,j),number(i,v),number(k,v)});
                }
            }
        }
        // Every long option has height at most 1/2.
        for(int i=6;i<N;i++)b[number(i,X)].hi=One/2;
        // Count projection steps to both ends of a terminal conflict.
        int d[N][N];
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)
            d[i][j]=(i==j?0:(parent[j]&bit(i))?1:99);
        for(int k=6;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)
            d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
        constexpr int cap[]={0,0,113,201,258,297,326,347};
        for(int i=0;i<N;i++){
            int t=99;
            for(int j=0;j<N;j++)for(int k=j+1;k<N;k++)
                if((adj[j]&bit(k))&&(k>=6||j/3!=k/3))
                    t=min(t,d[i][j]+d[i][k]);
            if(t<=7)b[number(i,X)].hi=int(cosine::Wide(cap[t])*One/1000+1);
        }
    }

    bool test(Box b,int depth){
        ++boxes;
        long long previous=-1;
        for(int pass=0;pass<32;pass++){
            long long size=0;
            for(auto [i,j,k]:sums){
                auto &a=b[i],&d=b[j],&c=b[k];
                if(!a.meet(One-d.hi-c.hi,One-d.lo-c.lo)||
                   !d.meet(One-a.hi-c.hi,One-a.lo-c.lo)||
                   !c.meet(One-a.hi-d.hi,One-a.lo-d.lo))return true;
            }
            for(auto [i,j]:pairs)
                if(!b[i].meet(0,One-b[j].lo)||!b[j].meet(0,One-b[i].lo))return true;
            for(auto [i,j,k]:products)
                if(!cosine::product(b[i],b[j],b[k]))return true;
            for(int i=0;i<X*(X+1)/2;i++)size+=b[i].hi-b[i].lo;
            if(previous>=0 && previous-size<=16)break;
            previous=size;
        }
        if(!depth||++steps>100000)return false;
        int split=-1,width=1;
        for(int i=0;i<N;i++){
            int j=cosine::number(i,X);
            if(b[j].hi-b[j].lo>width){
                width=b[j].hi-b[j].lo; split=j;
            }
        }
        if(split<0)return false;
        int mid=(b[split].lo+b[split].hi)/2;
        Box other=b;
        b[split].hi=other[split].lo=mid;
        return test(b,depth-1)&&test(other,depth-1);
    }
    bool refuted(){
        Box b{};
        build(b);
        steps=0;
        return test(b,64);
    }
} geometry;

// Any permitted equality of slots in a formal square has to
// involve a full context. Two contexts linked by a contact
// cannot share a ray.
int context(int x){
    if(x<6)return x/3;
    return (x<N?x:x-B)-4;
}
Mask slots(int x){
    if(x<6)return x<3?7:56;
    if(x>=N)x-=B;
    return bit(x)|bit(x+B);
}
bool linked(int a,int b){
    if(context(a)==context(b))return true;
    Mask t=slots(a),u=slots(b);
    while(t)if(adj[pop(t)]&u)return true;
    return false;
}
bool mayEqual(int a,int b){
    return (a<6||b<6)&&!linked(a,b);
}
bool allowed(int x,int y){
    if(linked(x,y))return false;
    for(Mask t=adj[x];t;){
        int a=pop(t);
        for(Mask u=adj[a]&adj[y];u;){
            int b=pop(u);
            if(context(x)==context(a)||context(a)==context(b)||
               context(b)==context(y))return false;
            if(!mayEqual(x,b)&&!mayEqual(a,y))return false;
        }
    }
    return true;
}
void toggle(int x,int y){
    adj[x]^=bit(y);
    adj[y]^=bit(x);
}

// For each cell, which single projection edge deletions
// make a given long option unreachable?
using Cuts=array<Wide,9>;
Cuts loss[N], start;
Wide projections;
void deletionEffects(){
    projections=0;
    start.fill(0);
    int link=0;
    for(int i=6;i<N;i++){
        loss[i].fill(0);
        Mask seen=0;
        for(Mask t=parent[i];t;){
            int p=pop(t);
            assert(link<64);
            Wide e=Wide(1)<<link++;
            projections|=e;
            for(Mask w=reach[p];w;){
                int j=pop(w);
                Wide q=loss[p][j]|e;
                start[j]|=e;
                if(seen&bit(j))loss[i][j]&=q;
                else loss[i][j]=q;
                seen|=bit(j);
            }
        }
        assert(seen==reach[i]);
    }
}
bool essential(Cuts &s,int x,int y,Mask hit){
    while(hit){
        int j=pop(hit);
        s[j]&=loss[x][j]|loss[y][j];
    }
    Wide w=0;
    for(Wide q:s)w|=q;
    return w==projections;
}

// Enumerate terminal conflicts. Every projection edge and
// every terminal edge must be essential in the final cover.
struct Conflict{int x,y; Mask hit;};
vector<Conflict> options;
Wide covers[9];
void solve(Mask hit,Mask twice,Wide open,Wide chosen,Cuts cuts){
    ++calls;
    int required=0;
    bool saving=false;
    for(int i=0;i<6;i++)required+=popcount(adj[i])<3;
    for(int i=6;i<N;i++){
        int goal=popcount(parent[i])<2?2:3;
        int lack=goal-popcount(adj[i]);
        if(lack>0){
            required+=lack;
            if(!thin)saving=true;
        }
    }
    if(required-saving>2*(9-popcount(hit)))return;
    if(hit==All){
        int low=0;
        for(int i=0;i<6;i++)if(popcount(adj[i])<3)return;
        for(int i=6;i<N;i++){
            if(popcount(adj[i])<2)return;
            low+=popcount(adj[i])<3||popcount(parent[i])<2;
        }
        if(low>1)return;
        tested[low]++;
        if(!geometry.refuted()){
            ++residual;
            for(auto v:adj)printf("%u ",v);
            puts("");
        }
        return;
    }
    Wide best=0;
    int minimum=65;
    for(Mask z=All^hit;z;){
        Wide q=open&covers[pop(z)];
        if(!q)return;
        if(popcount(q)<minimum){best=q;minimum=popcount(q);}
    }
    while(best){
        Wide b=best&-best;
        best-=b;open-=b;
        auto [x,y,c]=options[countr_zero(b)];
        Cuts a=cuts;
        if(!essential(a,x,y,c)||!allowed(x,y))continue;
        Mask t=twice|(c&hit);
        bool redundant=false;
        for(Wide f=chosen;f;f&=f-1){
            if((options[countr_zero(f)].hit&~t)==0){redundant=true;break;}
        }
        if(redundant)continue;
        toggle(x,y);
        solve(hit|c,t,open,chosen|b,a);
        toggle(x,y);
    }
}
void finish(){
    fill_n(adj,K,0);
    for(int i=0;i<6;i++)adj[i]=slots(i)^bit(i);
    for(int i=6;i<N;i++){
        int h=i+B;
        toggle(i,h);
        for(Mask t=parent[i];t;){
            int j=pop(t);
            if(!allowed(j,h))return;
            toggle(j,h);
        }
    }
    deletionEffects();
    options.clear();
    fill_n(covers,9,Wide(0));
    Mask covered=0;
    int spare[N]{};
    for(int j=1;j<N;j++)for(int i=0;i<j;i++){
        if((parent[j]&bit(i))||(adj[j]&bit(i)))continue;
        Mask w=reach[i]&reach[j];
        Cuts a=start;
        if(!w||!essential(a,i,j,w)||!allowed(i,j))continue;
        assert(options.size()<63);
        ++spare[i];++spare[j];covered|=w;
        for(Mask m=w;m;)covers[pop(m)]|=Wide(1)<<options.size();
        options.push_back({i,j,w});
    }
    if(covered!=All)return;
    int low=0;
    for(int i=0;i<N;i++){
        int d=popcount(adj[i])+spare[i];
        if(d<(i<6?3:2))return;
        if(i>=6)low+=d<3||popcount(parent[i])<2;
    }
    if(low>1)return;
    solve(0,0,(Wide(1)<<options.size())-1,0,start);
}

// Relabel the two full contexts and their slots. Compare the
// sorted lists of reachability masks, ignoring parent ties.
vector<array<Mask,512>> permutations;
void init(){
    for(int i=0;i<3;i++)reach[i]=7u<<(3*i),reach[i+3]=73u<<i;
    for(int swap:{0,1}){
        array<int,3>a={0,1,2};
        do{
            array<int,3>c={0,1,2};
            do{
                array<Mask,512> q{};
                for(int p=0;p<512;p++)for(int l=0;l<9;l++)if(p&bit(l))
                    q[p]|=bit(swap?3*c[l%3]+a[l/3]:3*a[l/3]+c[l%3]);
                permutations.push_back(q);
            }while(next_permutation(c.begin(),c.end()));
        }while(next_permutation(a.begin(),a.end()));
    }
}
int compare(const array<Mask,512>& q,int n){
    Mask ids[N];
    for(int i=6;i<n;){
        int j=i+1;
        while(j<n&&popcount(reach[j])==popcount(reach[i]))++j;
        Mask first=512;
        for(int u=i;u<j;u++)first=min(first,ids[u]=q[reach[u]]);
        if(first!=reach[i])return first<reach[i]?-1:1;
        if(j>i+1){
            for(int u=i+1;u<j;u++)for(int v=u;v>i&&ids[v]<ids[v-1];--v)
                std::swap(ids[v],ids[v-1]);
            for(int u=i;u<j;u++)if(ids[u]!=reach[u])
                return ids[u]<reach[u]?-1:1;
        }
        i=j;
    }
    return 0;
}
int key(Mask p){return p+512*popcount(p);}
void extend(int n);
void choose(int n,Mask available,Mask inputs,Mask p){
    if(inputs&&(n==6||key(p)>=key(reach[n-1]))){
        bool single=popcount(inputs)==1;
        // Put single-parent vertices last in a tie. Among the
        // other vertices sort in order of parent masks.
        bool ordered=n==6||reach[n-1]!=p||single||
                     (popcount(parent[n-1])>=2&&parent[n-1]<=inputs);
        if(ordered&&(!single||!thin)){
            reach[n]=p;parent[n]=inputs;
            bool least=true;
            for(auto& q:permutations)if(compare(q,n+1)<0){least=false;break;}
            if(least){
                thin+=single;
                extend(n+1);
                thin-=single;
            }
        }
    }
    if(p==All)return;
    while(available){
        int i=pop(available);
        if(!(reach[i]&~p))continue;
        if(i<6&&(inputs&slots(i)))continue;

        // Every input retains a private cell.
        bool ok=true;
        for(Mask t=inputs;t;){
            int j=pop(t);
            Mask q=reach[i];
            for(Mask u=inputs^bit(j);u;)q|=reach[pop(u)];
            if(!(reach[j]&~q)){ok=false;break;}
        }
        if(!ok)continue;

        // Two short options cannot have two physically
        // different common neighbours.
        Mask now=inputs|bit(i);
        for(int j=6;j<n;j++){
            Mask common=now&(parent[j]|bit(j));
            if(popcount(common)<2)continue;
            if(popcount(common>>6)>=2||(common&bit(j))){ok=false;break;}
            if(common>>6){
                int u=countr_zero(common&~Mask(63));
                if(((common&7)&&(parent[u]&7))||
                   ((common&56)&&(parent[u]&56))){ok=false;break;}
            }
        }
        if(ok)choose(n,available,now,p|reach[i]);
    }
}
void extend(int n){
    ++visited[n];
    if(n==N){finish();return;}
    choose(n,bit(n)-1,0,0);
}
}
int main(){
    init();
    extend(6);
    printf("orders");
    for(int i=6;i<=N;i++)printf(" %lld",visited[i]);
    printf("\nsearch %lld graphs %lld + %lld boxes %lld residual %lld\n",
           calls,tested[0],tested[1],boxes,residual);
    assert(visited[N]==2625294 && calls==7186431);
    assert(tested[0]==39 && tested[1]==1339 && boxes==109882 && !residual);
}
