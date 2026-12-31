// 057zx. Both directions absent, twelve common rays.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B=uint32_t;
B bit(int i){return B(1)<<i;}
int low(B t){return countr_zero(t);}
constexpr int n=12;
constexpr B F=(B(1)<<n)-1;
B g[n],inside;vector<B>tri,edges,trans;
int t,id;
long long trials=0,passed=0;

// Strict comparisons of absolute projections at marked pairs.
bool dag(B marks){
    B adj[n]{};
    for(B f=marks;f;f&=f-1){
        B e=edges[low(f)];int x=low(e),y=low(e&(e-1));
        adj[y]=g[x]&~bit(y);adj[x]=g[y]&~bit(x);
    }
    B left=F;
    while(left){
        B ready=0;
        for(B f=left;f;f&=f-1)if(!(adj[low(f)]&left))ready|=bit(low(f));
        if(!ready)return false;
        left&=~ready;
    }
    return true;
}
// Weight-one rays form a bipartite graph. Every other ray is
// perpendicular to at most two of them.
bool cone(B S){
    for(auto adj:g)if(popcount(adj&S)>2)return false;
    B left=S,a=0,b=0;
    while(left){
        B z=bit(low(left));
        B* colour=&a;
        while(z){
            if(z&(colour==&a?b:a))return false;
            z&=left;
            left&=~z;
            *colour|=z;
            B v=0;
            for(B f=z;f;f&=f-1)v|=g[low(f)]&S;
            z=v;
            colour=colour==&a?&b:&a;
        }
    }
    return true;
}
// Propagate weights in every triple and marked pair. A weight
// cannot vanish. Zero in this array denotes an unknown weight.
int w[n],occ[n];
bool weights(B S,B marked){
    fill(w,w+n,0);
    for(B f=S;f;f&=f-1)w[low(f)]=1;
    vector<B>blocks=tri;
    for(B f=marked;f;f&=f-1)blocks.push_back(edges[low(f)]);
    bool change;
    do{
        change=false;
        for(B b:blocks){
            int sum=1;B missing=0;
            for(B f=b;f;f&=f-1){
                int j=low(f);
                if(w[j])sum-=w[j];
                else missing|=bit(j);
            }
            if(!missing&&sum)return false;
            if(popcount(missing)==1){
                if(!sum)return false;
                w[low(missing)]=sum;
                if(sum==1)S|=missing;
                change=true;
            }
        }
    }while(change);
    return cone(S);
}
B one;int d[n],r0[n];B tt[n];
long long step[7]{};
long long nodes,finals,actual;
long long allocations,models,big;
#include "external_contacts.hpp"
// Test the attempted selection of one absent normal. Here x marks
// pairs spanning that normal, y marks pairs with the retained leaves.
struct Active{
    B x,y,s,h;
    vector<B> options;
    void prepare(B X,B Y,B H,B S){
        x=X;y=Y;h=H;s=S;options.clear();
        for(B u:trans){
            bool ok=true;
            for(B f=x|h;f;f&=f-1)if(!(u&edges[low(f)])){ok=false;break;}
            if(ok)options.push_back(u);
        }
    }
    // Each viable F choice needs an opposing pair in its set of
    // selected leaves. Check the resulting projection comparisons.
    struct Match{
        B dirs[21]{},single[9]{};
        int L;
        vector<B> need;
        struct State{B open[9]{},opp[9]{};};
        bool valid(const State& q)const{
            B order[21]{};
            copy(dirs,dirs+n+L,order);
            for(int i=0;i<L;i++)if(single[i])order[low(single[i])]|=q.opp[i]<<n;
            B live=bit(n+L)-1;
            while(live){
                B ready=0;
                for(B f=live;f;f&=f-1)if(!(order[low(f)]&live))ready|=bit(low(f));
                if(!ready)return false;
                live&=~ready;
            }
            return true;
        }
        bool run(State state){
            int best=1000;B row=0;
            for(B m:need){
                int cost=0;
                for(B f=m;f;f&=f-1){
                    int j=low(f);
                    if(state.opp[j]&m){cost=-1;break;}
                    cost+=popcount(state.open[j]&m);
                }
                if(!cost)return false;
                if(cost>0&&cost<best){best=cost;row=m;}
            }
            if(!row)return valid(state);
            for(B f=row;f;f&=f-1){
                int i=low(f);
                for(B u=state.open[i]&(f&(f-1));u;u&=u-1){
                    int j=low(u);
                    state.open[i]&=~bit(j);state.open[j]&=~bit(i);
                    State q=state;
                    q.opp[i]=bit(j);q.opp[j]=bit(i);
                    q.open[i]=q.open[j]=0;
                    for(int t=0;t<L;t++)q.open[t]&=~(bit(i)|bit(j));
                    if(run(q))return true;
                }
            }
            return false;
        }
    };
    // The projected graph has n + L vertices. Every retained leaf
    // completes at least one mark or singleton.
    bool exact(const Side& side)const{
        ++nodes;
        int L=side.L;
        Match m;m.L=L;B* dirs=m.dirs;
        B contact[n]{},req[9]{};
        int hits[9]{};
        for(int i=0;i<L;i++){
            B c=side.label[i],r=c&s;
            for(B f=c;f;f&=f-1)contact[low(f)]=bit(n+i);
            if(r){
                int j=low(r);m.single[i]=r;
                dirs[n+i]=g[j];dirs[j]=c^r;
                req[i]=r;hits[i]++;
            }
            for(B f=y;f;f&=f-1)if(c&edges[low(f)]){
                hits[i]++;req[i]|=edges[low(f)];
            }
        }
        for(B f=x|h;f;f&=f-1){
            auto v=edges[low(f)];int i=low(v),j=low(v&(v-1));
            dirs[i]=(g[j]|contact[j])&~bit(i);
            dirs[j]=(g[i]|contact[i])&~bit(j);
        }
        Match::State q;
        if(!m.valid(q))return false;
        ++finals;
        B* open=q.open;
        for(int i=0;i<L;i++)for(int j=0;j<i;j++)
            if(!(side.label[i]&side.neighbors[j])){
                open[i]|=bit(j);open[j]|=bit(i);
            }
        for(B u:options){
            B pick=0;bool fail=false;
            for(int j=0;j<L;j++){
                if(!(u&side.label[j])){
                    pick|=bit(j);
                }else if(popcount(u&req[j])!=hits[j]){fail=true;break;}
            }
            if(!fail){
                bool can=false;
                for(B t=pick;t;t&=t-1)if(open[low(t)]&pick){can=true;break;}
                if(!can)return false;
                m.need.push_back(pick);
            }
        }
        if(!m.run(q))return false;
        ++actual;
        return true;
    }
};
// Bounds on F using the maximum possible order before identifying
// any leaves. m and k are lower bounds on degree and the number
// of contacts to other bases, respectively.
struct Pattern{
    B x,y,h,s;
    int a,b,z,T,maxN;
    B leaves[2],uh;
    bool viable(){
        ++step[0];
        B paired[12]{};
        for(B f=x|y|h;f;f&=f-1){
            auto v=edges[low(f)];
            for(B u=v;u;u&=u-1)paired[low(u)]|=v^bit(low(u));
        }
        int m[n]{},k[n]{};
        for(int i=0;i<n;i++){
            int r=r0[i]+popcount(paired[i])+bool(s&bit(i));occ[i]=r;
            int both=(leaves[0]&leaves[1]&bit(i))||bool(s&bit(i));
            int single=(leaves[0]|leaves[1]|s|uh)&bit(i)?1:0;
            m[i]=max({d[i]+both+single,2*r+(r==1),3});
            if(r>min(T-9,5)||m[i]>d[i]+2-bool(uh&bit(i))||m[i]>maxN-19)return false;
        }
        ++step[1];
        for(int i=0;i<n;i++){
            B mate=paired[i]|tt[i];
            for(B f=g[i];f;f&=f-1){
                int j=low(f);
                if(mate&bit(j))k[i]+=occ[j]-1;
                else{
                    k[i]+=occ[j];
                    if(m[i]+m[j]>maxN-15)return false;
                }
            }
            k[i]+=max(0,m[i]-(d[i]+2*occ[i]-popcount(mate)));
            if(k[i]+occ[i]>T-6)return false;
        }
        for(B t:tri){
            int sum=0,all=T-1;
            for(B f=t;f;f&=f-1){
                int i=low(f);
                sum+=m[i];all+=occ[i]-1-k[i];
            }
            if(sum>maxN-12||all<0)return false;
        }
        ++step[2];
        if(!weights(s,x|y|h))return false;
        ++step[3];
        for(B u:trans)if((s&u)==s){
            bool good=true;
            for(B f=x|y|h;f;f&=f-1)if(!(u&edges[low(f)])){good=false;break;}
            if(good)return false;
        }
        ++step[4];
        static Active act;
        Planner left,right;
        left.prepare(s,x,h,z+a);
        act.prepare(y,x,h,s);
        erase_if(left.good,[&](const Side& a){return !act.exact(a);});
        if(left.good.empty())return false;
        ++step[5];
        right.prepare(s,y,h,z+b);
        act.prepare(x,y,h,s);
        erase_if(right.good,[&](const Side& a){return !act.exact(a);});
        if(right.good.empty())return false;
        ++step[6];
        long long product=1LL*left.good.size()*right.good.size();
        models+=product;big=max(big,product);
        for(auto& u:left.good)for(auto& v:right.good)joint(s,h,u,v,T);
        return true;
    }
};
// Enumerate singleton sets after choosing the marks.
void examine(B x,B y,B h,B ux,B uy,B uh){
    int a=popcount(x),b=popcount(y),e=popcount(h);
    if(a<b||t+b<4-bool(e))return;
    B can=F&~(ux|uy),need=can&~inside,opt=can&inside;
    int lo=max({0,6-b,12-(t+a+b+e),popcount(need)});
    int hi=min({9-e-a,n-2*a-2*e,popcount(can)});
    if(lo>hi)return;
    if(!dag(x|h)||!dag(y|h))return;
    ++trials;
    for(B sub=opt;;sub=(sub-1)&opt){
        B s=need|sub;
        int z=popcount(s);
        if(z>=lo&&z<=hi){
            int T=t+a+b+e+z,N=n+2*z+a+b+bool(e);
            Pattern p{x,y,h,s,a,b,z,T,N,{ux^uh,uy^uh},uh};
            if(p.viable()){
                ++passed;
            }
        }
        if(!sub)break;
    }
}
// Try an unmarked edge, an X or Y completion, or the common h.
void solve(int i,B x,B y,B h,B ux,B uy,B uh){
    if(i==int(edges.size())){examine(x,y,h,ux,uy,uh);return;}
    if(popcount(y)>popcount(x)+int(edges.size())-i||t+popcount(y)+int(edges.size())-i<3)return;
    B v=edges[i],u=bit(i);
    solve(i+1,x,y,h,ux,uy,uh);
    if(!(ux&v))solve(i+1,x|u,y,h,ux|v,uy,uh);
    if(!(uy&v))solve(i+1,x,y|u,h,ux,uy|v,uh);
    if(!((ux|uy|one)&v)&&popcount(h)<3){
        bool ok=true;
        for(B f=v;f;f&=f-1){
            int j=low(f);
            if(g[j]&uh)ok=false;
            for(B t=uh;t;t&=t-1)if(g[j]&g[low(t)])ok=false;
        }
        if(ok)solve(i+1,x,y,h|u,ux|v,uy|v,uh|v);
    }
}
void stats(){
    cerr<<"graphs "<<id<<" trials "<<trials<<" passed "<<passed;
    for(int i=0;i<7;i++)cerr<<" "<<i<<":"<<step[i];
    cerr<<" nodes "<<nodes<<" finals "<<finals<<" actual "<<actual<<" allocations "<<allocations<<" models "<<models<<" max "<<big<<" starts "<<starts<<" visits "<<visits<<" survivors "<<checked<<"\n";
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    while(cin>>g[0]){
        ++id;for(int i=1;i<n;i++)cin>>g[i];assert(cin);
        tri.clear();inside=0;edges.clear();one=0;
        fill(r0,r0+n,0);fill(tt,tt+n,0);
        for(B a=F;a;a&=a-1){
            int i=low(a);
            d[i]=popcount(g[i]);
            if(d[i]==1)one|=bit(i);
            for(B b=g[i]&(a&(a-1));b;b&=b-1){
                int j=low(b);
                B c=g[i]&g[j];
                if(!c)edges.push_back(bit(i)|bit(j));
                else if(low(c)>j){
                    B t=c|bit(i)|bit(j);tri.push_back(t);inside|=t;
                    for(B f=t;f;f&=f-1){int u=low(f);r0[u]++;tt[u]|=t^bit(u);}
                }
            }
        }
        assert(edges.size()<32);
        t=tri.size();trans.clear();
        for(B u=0;u<=F;u++){
            bool ok=true;
            for(B f=u;f;f&=f-1)if(g[low(f)]&u){ok=false;break;}
            if(ok)for(B b:tri)if(!(b&u)){ok=false;break;}
            if(ok)trans.push_back(u);
        }
        solve(0,0,0,0,0,0,0);
        if(id%5000==0)stats();
    }
    assert(cin.eof()&&id==126864);
    stats();
    return checked?2:0;
}
