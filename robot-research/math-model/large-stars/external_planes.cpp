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

// One side. Store the neighbours in F of each leaf and forbid
// both an extra triangle and two common neighbours on adding a group.
struct Side{
    B label[8]{},neighbors[8]{};
    int L;
    bool take(int j,B c){
        B nb=0;
        for(B f=c;f;f&=f-1)nb|=g[low(f)];
        if((neighbors[j]&nb)||(label[j]&nb))return false;
        label[j]|=c;neighbors[j]|=nb;
        return true;
    }
    void drop(int j,B c){
        B nb=0;
        for(B f=c;f;f&=f-1)nb|=g[low(f)];
        label[j]&=~c;neighbors[j]&=~nb;
    }
};

// Each leaf must first be assigned a marked pair or a singleton.
// Additional contacts are optional except at degree one in F.
struct Planner{
    B s,spare;
    int L,na;
    B atoms[12];
    vector<Side>good;
    void finish(Side& a){++allocations;a.L=L;good.push_back(a);}
    void assign(Side& a,B left){
        if(!left){finish(a);return;}
        int f=low(left);left^=bit(f);
        for(int j=0;j<L;j++)if(a.take(j,bit(f))){
            assign(a,left);a.drop(j,bit(f));
        }
        if(popcount(g[f])>1)assign(a,left);
    }
    void partition(Side& a,int at,int groups){
        if(groups+na-at<L)return;
        if(at==na){assign(a,spare);return;}
        B c=atoms[at];
        for(int j=0;j<=groups&&j<L;j++){
            if((a.label[j]&s)&&(c&s))continue;
            if(!a.take(j,c))continue;
            partition(a,at+1,groups+(j==groups));
            a.drop(j,c);
        }
    }
    void prepare(B S,B x,B h,int cap){
        s=S;
        na=0;spare=F&~s;
        if(h)spare&=~edges[low(h)];
        for(B f=x;f;f&=f-1){
            B c=edges[low(f)];
            atoms[na++]=c;
            spare&=~c;
        }
        for(B f=s;f;f&=f-1)atoms[na++]=bit(low(f));
        for(L=7;L<=cap;L++){
            Side a;
            partition(a,0,0);
        }
    }
};
long long starts=0,graphs=0,visits=0,checked=0;

// Keep X and Y as the two last vertices in the adjacency data.
// Only the square test may use these vertices. They never count
// towards the original bases, degrees, or colourings.
struct Finish{
    int N,T;
    B gmask;
    B bases[28]{},home[28]{};
    int r[28]{},need[28]{};
    struct State{
        B adj[30]{},possible[28]{};
        void edge(int x,int y){
            adj[x]|=bit(y);adj[y]|=bit(x);
        }
        bool can_add(int x,int y,B gmask)const{
            if(adj[x]&adj[y]&gmask)return false;
            for(B f=adj[x];f;f&=f-1)
                if(adj[low(f)]&adj[y])return false;
            return true;
        }
    };
    void insert(B b){
        assert(T<28);
        bases[T]=b;
        for(B f=b;f;f&=f-1){
            int x=low(f);
            home[x]|=bit(T);++r[x];
        }
        ++T;
    }
    bool prepare(const State& h,int R){
        T=0;
        for(int i=0;i<N+2;i++)for(int j=i+1;j<N+2;j++){
            B c=h.adj[i]&h.adj[j];
            if(popcount(c)>1)return false;
            if(i<N&&j<N&&(h.adj[i]&bit(j))&&(c&gmask)&&low(c)>j)
                insert(c|bit(i)|bit(j));
        }
        if(T!=R)return false;
        for(int i=0;i<N;i++){
            int shared=0;
            for(B f=h.adj[i]&gmask;f;f&=f-1){
                int j=low(f);
                if(home[i]&home[j])shared+=r[j]>1;
            }
            if(!r[i]||r[i]>(min(4,T-9)))return false;
            need[i]=2*r[i]+(r[i]==1||shared<=1);
        }
        return true;
    }
    // Reserve missing mandatory extra neighbours at unit cost.
    bool valid(const State& h)const{
        int d[28],k[28];
        for(int i=0;i<N;i++){
            int cur=popcount(h.adj[i]&gmask);
            d[i]=max(need[i],cur);
            if(d[i]>N-19)return false;
            k[i]=d[i]-cur;
            for(B f=h.adj[i]&gmask;f;f&=f-1){
                int j=low(f);
                k[i]+=r[j]-bool(home[i]&home[j]);
                if(i>j&&!(home[i]&home[j]) && d[i]+d[j]>N-15)return false;
            }
            if(k[i]+r[i]>T-6)return false;
        }
        for(int i=0;i<N;i++)for(B f=h.adj[i]&((bit(i))-1);f;f&=f-1){
            int j=low(f);
            if(!(home[i]&home[j])&&k[i]+k[j]>T-4)return false;
        }
        for(int i=0;i<T;i++){
            int s=0,g=T-1;
            for(B f=bases[i];f;f&=f-1){
                int j=low(f);s+=d[j];g+=r[j]-1-k[j];
            }
            if(s>N-12||g<0)return false;
        }
        return true;
    }
    struct Best{
        int cost=1000;
        B picked=0;
    };
    // Find a current transversal with few available blockers.
    void find(const State& h,Best& best,B rem,B chosen,B banned,int cost)const{
        if(cost>=best.cost)return;
        if(!rem){
            best.cost=cost;best.picked=chosen;return;
        }
        int n=4;B opts=0;
        for(B f=rem;f;f&=f-1){
            B v=bases[low(f)]&~banned;
            int k=popcount(v);
            if(!k)return;
            if(k<n){n=k;opts=v;}
        }
        for(B t=opts;t;t&=t-1){
            int x=low(t);
            find(h,best,rem&~home[x],chosen|bit(x),banned|h.adj[x],
                 cost+popcount(h.possible[x]&chosen));
            if(!best.cost)return;
        }
    }
    // For a degree or transversal constraint, branch on the first
    // of its remaining options taken. A terminal graph is unresolved.
    void solve(State h)const{
        ++visits;
        if(!valid(h))return;
        for(int i=0;i<N;i++)for(B b=h.possible[i]&(bit(i)-1);b;b&=b-1){
            int j=low(b);
            if(!h.can_add(i,j,gmask)){
                h.possible[i]&=~bit(j);h.possible[j]&=~bit(i);
            }
        }
        int force=-1;
        B choices=0;
        for(int x=0;x<N;x++)if(popcount(h.adj[x]&gmask)<need[x]){
            if(!h.possible[x])return;
            if(force<0||popcount(h.possible[x])<popcount(choices)){force=x;choices=h.possible[x];}
        }
        Best best;
        find(h,best,bit(T)-1,0,0,0);
        if(!best.cost)return;
        auto branch=[&](int x,int y){
            h.possible[x]&=~bit(y);h.possible[y]&=~bit(x);
            State c=h;c.edge(x,y);
            solve(c);
        };
        if(force>=0&&popcount(choices)<best.cost){
            for(B f=choices;f;f&=f-1)branch(force,low(f));
        }else if(best.picked){
            for(B a=best.picked;a;a&=a-1){
                int x=low(a);
                for(B b=h.possible[x]&(a&(a-1));b;b&=b-1)branch(x,low(b));
            }
        }else{
            ++checked;
            return;
        }
    }
};
// Both assignments now fixed. Add the singleton edges and all
// possibilities for further neighbours of h in F.
void joint(B s,B h,const Side& X,const Side& Y,int R){
    int LX=n,LY=n+X.L,H=LY+Y.L,N=H+bool(h);
    B xl=(bit(X.L)-1)<<LX,yl=(bit(Y.L)-1)<<LY;
    Finish::State start;
    for(int i=0;i<n;i++)start.adj[i]=g[i];
    B unused=F;
    auto put=[&](const Side& side,int c,int offset){
        for(int i=0;i<side.L;i++){
            start.edge(c,offset+i);
            unused&=~side.label[i];
            for(B v=side.label[i];v;v&=v-1)start.edge(offset+i,low(v));
        }
    };
    put(X,N,LX);put(Y,N+1,LY);
    for(B f=s;f;f&=f-1){
        int i=low(f);
        assert(popcount(start.adj[i]&xl)==1&&popcount(start.adj[i]&yl)==1);
        start.edge(low(start.adj[i]&xl),low(start.adj[i]&yl));
    }
    if(h){
        start.edge(H,N);start.edge(H,N+1);
        for(B f=edges[low(h)];f;f&=f-1)start.edge(H,low(f));
        unused&=~edges[low(h)];
    }else unused=0;
    for(int i=n;i<N;i++)for(int j=n;j<i;j++)if(!(start.adj[i]&bit(j))){
        start.possible[i]|=bit(j);start.possible[j]|=bit(i);
    }
    B add=unused;
    for(;;add=(add-1)&unused){
        auto c=start;
        for(B f=add;f;f&=f-1)c.edge(H,low(f));
        ++starts;
        Finish p;p.N=N;p.gmask=bit(N)-1;
        if(p.prepare(c,R)){
            ++graphs;
            p.solve(c);
        }
        if(!add)break;
    }
}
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
