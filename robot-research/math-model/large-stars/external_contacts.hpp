// 057zo and 057zx. n is the order of the graph on F.
// Label and neighbour masks in Side refer to members of F.
// A leaf can be joined to several units but cannot gain another
// triangle or form a square.
#pragma once
static_assert(n==11||n==12);
struct Side{
    B label[9]{},neighbors[9]{};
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
        for(B f=h;f;f&=f-1)spare&=~edges[low(f)];
        for(B f=x;f;f&=f-1){
            B c=edges[low(f)];
            atoms[na++]=c;
            spare&=~c;
        }
        for(B f=s;f;f&=f-1)atoms[na++]=bit(low(f));
        for(L=18-n;L<=cap;L++){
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
    B bases[30]{},home[30]{};
    int r[30]{},need[30]{};
    struct State{
        B adj[32]{},possible[30]{};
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
        assert(T<30);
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
            if(!r[i]||r[i]>(min(n==11?4:5,T-9)))return false;
            need[i]=2*r[i]+(r[i]==1||shared<=1);
        }
        return true;
    }
    // Reserve missing mandatory extra neighbours at unit cost.
    bool valid(const State& h)const{
        int d[30],k[30];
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
    assert(N<=30);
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
        for(B q=h;q;q&=q-1){
            auto v=edges[low(q)];
            for(B f=v;f;f&=f-1)start.edge(H,low(f));
            unused&=~v;
        }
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
