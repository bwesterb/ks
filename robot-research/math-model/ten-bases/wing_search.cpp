// Blocking selections with X zero. See 089 and 056av.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using Mask=uint64_t;
Mask bit(int i){return Mask(1)<<i;}
constexpr int Limit=24;
int cyclic(int i){return i%3+1;}
int N;
int n;
int start_axes;
#include <log_order.hpp>

using RaySet=uint32_t;
RaySet rbit(int i){return RaySet(1)<<i;}
const int W=6;
constexpr int MAXE=W*64;
struct Row{
    Mask w[W]{};
    bool empty()const{Mask u=0;for(auto a:w)u|=a;return !u;}
    int size()const{int s=0;for(auto a:w)s+=popcount(a);return s;}
    bool has(int i)const{return w[i>>6]&bit(i&63);}
    void add(int i){w[i>>6]|=bit(i&63);}
    void drop(int i){w[i>>6]&=~bit(i&63);}
    Row operator&(Row u)const{for(int j=0;j<W;j++)u.w[j]&=w[j];return u;}
    bool subset(const Row& u)const{
        for(int j=0;j<W;j++)if(w[j]&~u.w[j])return false;
        return true;
    }
    int take(){
        for(int j=0;j<W;j++)if(w[j]){
            int k=countr_zero(w[j]);w[j]&=w[j]-1;return j*64+k;
        }
        assert(false);return -1;
    }
};
struct Edge{int x,y;};
Edge edges[MAXE];
int idx[30][30], count_edges;
long long records=0,nodes=0,leaves=0,n_rows=0;
array<RaySet,10> bases;
int colour[30],r[30],plane[30],mate[30],positive[30];
RaySet homes[30];
bool signok(int i,int x){return colour[x]==0||colour[x]==i;}

int a,b,c;
// Multiplicity in bases avoiding X and all its neighbours.
int cost[30];
int X,wings;
struct State{
    LogOrder logs;
    RaySet adj[30]{};
    int paid[2]{};
    Row open;
    bool ok(Edge e)const{
        auto [x,y]=e;
        if(adj[x]&adj[y])return false;
        for(RaySet t=adj[x];t;t&=t-1)
            if(adj[countr_zero(t)]&adj[y])return false;
        if(y<n)return logs.allowed(0,colour[x]^colour[y],x,y);
        if(wings==2 && (y==n || y==n+1)){
            // The test at multiplicity three suffices. At W=2
            // higher multiplicity is impossible by 056bp7.
            if(r[x]==3 || paid[y-n]+r[x]>5 || paid[0]+paid[1]+r[x]>a+b)return false;
        }
        if(plane[y]==3 && y>=n+2*wings-2){
            int d=cost[x];
            for(RaySet t=adj[y]&(rbit(n)-1);t;t&=t-1)d+=cost[countr_zero(t)];
            if(d>6-wings-c)return false;
        }
        RaySet w=adj[y]|(mate[y]<0?0:adj[mate[y]]);
        w&=rbit(n)-1;
        if(w){
            int z=countr_zero(w);
            return logs.allowed(plane[y],colour[x]^colour[z],x,z);
        }
        return true;
    }
    void join(int x,int y){adj[x]|=rbit(y);adj[y]|=rbit(x);}
    bool take(int j){
        auto [x,y]=edges[j];
        open.drop(j);
        if(y<n)logs.edge(colour[x]^colour[y],x,y);
        else{
            RaySet w=adj[y]|(mate[y]<0?0:adj[mate[y]]);
            w&=rbit(n)-1;
            if(w){
                int z=countr_zero(w);
                logs.merge(plane[y],colour[x]^colour[z],x,z);
            }
            if(wings==2 && (y==n||y==n+1))paid[y-n]+=r[x];
        }
        join(x,y);
        return logs.ok();
    }
    bool init(){
        for(auto f:bases)for(RaySet t=f;t;t&=t-1){
            int x=countr_zero(t);
            adj[x]|=f&~rbit(x);
        }
        for(int x=n+2*wings-2;x<start_axes;x++)join(x,start_axes-1+plane[x]);
        logs.fill();
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(adj[x]&rbit(y)){
            int d=colour[x]^colour[y];
            assert(d);
            logs.edge(d,x,y);
        }
        for(int h=n+2*wings-2;h<start_axes;h++){
            RaySet all=adj[h]&(rbit(n)-1);
            if(plane[h]==3){
                int d=0;
                for(RaySet t=all;t;t&=t-1)d+=cost[countr_zero(t)];
                if(d>6-wings-c)return false;
            }
            assert(all);
            int x=countr_zero(all);
            for(RaySet t=all&(all-1);t;t&=t-1){
                int y=countr_zero(t);
                logs.merge(plane[h],colour[x]^colour[y],x,y);
            }
        }
        if(!logs.ok())return false;
        count_edges=0;
        for(auto& row:idx)for(auto& x:row)x=-1;
        for(int x=0;x<n;x++)for(int y=x+1;y<start_axes;y++){
            if(adj[x]&rbit(y))continue;
            if(y<n?colour[x]==colour[y]:signok(plane[y],x)!=positive[y])continue;
            Edge e{x,y};
            if(!ok(e))continue;
            int j=count_edges++;
            assert(j<MAXE);
            idx[x][y]=idx[y][x]=j;
            edges[j]=e;
            open.add(j);
        }
        return true;
    }
};
vector<Row> rows;
// Enumerate independent transversals of the initial graph. Each
// needs at least one further perpendicular pair inside it.
void enumerate(const State& h, RaySet left,RaySet chosen,RaySet banned,Row row){
    if(!left){rows.push_back(row);return;}
    int b=countr_zero(left);
    for(RaySet t=bases[b]&~banned;t;t&=t-1){
        int x=countr_zero(t);
        Row q=row;
        for(RaySet a=chosen;a;a&=a-1){
            int j=idx[x][countr_zero(a)];
            if(j>=0)q.add(j);
        }
        enumerate(h,left&~homes[x],chosen|rbit(x),banned|h.adj[x],q);
    }
}

void lower(const State& h){
    // Each second-wing slot needs an anchor.
    for(int y=n;y<n+2*wings-2;y++){
        Row q;
        for(int x=0;x<n;x++)if(idx[x][y]>=0)q.add(idx[x][y]);
        rows.push_back(q);
    }
    // A row slot needs a contact to a disjoint row.
    for(int i=wings;i<10;i++){
        RaySet other=0;
        for(int j=wings;j<10;j++)if(!(bases[i]&bases[j]))other|=bases[j];
        for(auto v=bases[i];v;v&=v-1){
            int x=countr_zero(v);
            if(h.adj[x]&other)continue;
            Row q;
            for(auto w=other;w;w&=w-1){
                int j=idx[x][countr_zero(w)];
                if(j>=0)q.add(j);
            }
            rows.push_back(q);
        }
    }
}

// Every active slot in the other nine bases needs an active blocker
// in a disjoint basis when either of the first two axes is selected.
void directed(const State& h){
    for(int p=start_axes;p<start_axes+2;p++)for(int i=1;i<10;i++){
        RaySet other=0;
        for(int j=1;j<10;j++)if(!(bases[i]&bases[j]))other|=bases[j];
        other&=~h.adj[p];
        for(auto v=bases[i]&~h.adj[p];v;v&=v-1){
            int x=countr_zero(v);
            if(h.adj[x]&other)continue;
            Row q;
            for(auto w=other;w;w&=w-1){
                int j=idx[x][countr_zero(w)];
                if(j>=0)q.add(j);
            }
            rows.push_back(q);
        }
    }
}

int frequency[MAXE];
void prepare(const State& h){
    rows.clear();
    lower(h);directed(h);
    if(none_of(rows.begin(),rows.end(),[](auto& row){return row.empty();}))
        enumerate(h,rbit(10)-1,0,rbit(X),Row{});
    stable_sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.size()<b.size();});
    // A row containing another can be dropped. Limit the test to
    // short subrows to avoid a quadratic sweep through all colourings.
    int kept=0;
    for(auto& row:rows){
        bool skip=false;
        for(int i=0;i<min(kept,80);i++)if(rows[i].subset(row)){skip=true;break;}
        if(!skip)rows[kept++]=row;
    }
    rows.resize(kept);

    n_rows+=rows.size();
    fill(frequency,frequency+count_edges,0);
    for(auto q:rows)while(!q.empty())frequency[q.take()]++;
    for(int e=0;e<count_edges;e++)frequency[e]=100*frequency[e]/(1+rows.size());
}

// Discard impossible single edges. Record static conflicts between
// two edges by testing the second with the first explicitly present.
Row conflict[MAXE];
void conflicts(State &h){
    for(auto& row:conflict)row={};
    for(int e=0;e<count_edges;e++)if(h.open.has(e)){
        State child=h;
        if(!child.take(e)){h.open.drop(e);continue;}
        for(int f=e+1;f<count_edges;f++)if(h.open.has(f)&&!child.ok(edges[f])){
            conflict[e].add(f);conflict[f].add(e);
        }
    }
}

// Store, for each edge, the rows containing it.
using Wide=Mask __attribute__((vector_size(64)));
vector<Wide> contains[MAXE],live[MAXE+2];
int groups;
void index_rows(){
    groups=(rows.size()+511)/512;
    live[0].assign(groups,Wide{});
    for(int e=0;e<count_edges;e++)contains[e].assign(groups,Wide{});
    int j=0;
    for(auto q:rows){
        int g=j/512, w=j/64%8, t=j%64;
        live[0][g][w]|=bit(t);
        while(!q.empty()){int e=q.take();contains[e][g][w]|=bit(t);}
        ++j;
    }
}
void solve(State h,int depth,int incoming=-1){
    nodes++;
    if(nodes%1000000==0)cerr<<"graphs "<<records<<" nodes "<<nodes<<" leaves "<<leaves<<'\n';
    Row best;

    int minimum=MAXE+1,bestScore=-1024;
    auto priority=[&](int e){
        return (conflict[e]&h.open).size()-frequency[e];
    };
    auto filter=[&](Row choices){
        int n=choices.size();
        if(!n)return false;

        if(n<minimum){minimum=n;best=choices;bestScore=-1024;}
        if(n==minimum && n<=6 && n>1){
            auto d=choices;
            int score=0,lo=MAXE;
            while(!d.empty()){
                int v=priority(d.take());
                lo=min(lo,v);score+=v;
            }
            score+=2*lo;
            if(score>bestScore){bestScore=score;best=choices;}
        }
        // No edge conflicting with every option can be present.
        if(n<=3){
            Row common=conflict[choices.take()];
            while(!choices.empty())common=common&conflict[choices.take()];
            for(int i=0;i<W;i++)h.open.w[i]&=~common.w[i];
        }
        return true;
    };
    Row pool=h.open;
    while(!pool.empty()){
        int i=pool.take();
        if(!h.ok(edges[i]))h.open.drop(i);
    }

    auto &here=live[depth],&later=live[depth+1];
    later.resize(groups);
    int pool_id[MAXE],pool_n=0;
    for(Row q=h.open;!q.empty();)pool_id[pool_n++]=q.take();
    for(int j=0;j<groups;j++){
        Wide l=here[j];
        if(incoming>=0)l&=~contains[incoming][j];
        later[j]=l;
        Wide a{},b{},c{},d{};
        for(int i=0;i<pool_n;i++){
            Wide q=contains[pool_id[i]][j];
            d|=q&c;c|=q&b;b|=q&a;a|=q;
        }
        Wide bad=l&~a;
        Mask fail=0;
        for(int w=0;w<8;w++)fail|=bad[w];
        if(fail)return;
        Wide shortrow=l&~d;
        for(int w=0;w<8;w++)for(Mask m=shortrow[w];m;m&=m-1){
            auto& row=rows[512*j+64*w+countr_zero(m)];
            if(!filter(row&h.open))return;
        }
    }
    if(minimum>3)for(int j=0;j<groups;j++){
        auto &l=later[j];
        for(int w=0;w<8;w++)for(Mask m=l[w];m;m&=m-1){
            auto& row=rows[512*j+64*w+countr_zero(m)];
            if(!filter(row&h.open))return;
        }
    }
    if(best.empty()){
        leaves++;
        cout<<"unresolved "<<records;
        for(int x=0;x<N;x++)cout<<" "<<h.adj[x];
        cout<<endl;
        return;
    }
    best=best&h.open;
    while(!best.empty()){

        auto q=best;int e=q.take();
        int highest=priority(e);
        while(!q.empty()){
            int f=q.take(),v=priority(f);
            if(v>highest){highest=v;e=f;}
        }
        best.drop(e);
        State c=h;
        if(c.take(e))solve(c,depth+1,e);
        h.open.drop(e);
    }
}

void read_input(){
    string s;
    cin>>b>>c>>s;
    n=s.size();assert(12<=n&&n<=Limit);
    for(int i=0;i<N;i++){
        mate[i]=-1;homes[i]=0;cost[i]=0;
        if(i<n)colour[i]=s[i]-'0';
        if(i>=n&&i<start_axes){
            int v;cin>>v;
            plane[i]=abs(v);positive[i]=v>0;
        }
    }
    if(wings==2){mate[n]=n+1;mate[n+1]=n;}
    bases[0]=rbit(X-2)|rbit(X-1)|rbit(X);
    bases[1]=rbit(n)|rbit(n+1)|rbit(X);
    for(int j=wings;j<10;j++){
        bases[j]=0;
        for(int k=0;k<3;k++){
            int v;cin>>v;
            bases[j]|=rbit(v);
        }
        assert(popcount(bases[j])==3);
        if(j<10-c)for(auto t=bases[j];t;t&=t-1)cost[countr_zero(t)]++;
    }
    for(int j=0;j<10;j++)for(auto t=bases[j];t;t&=t-1)homes[countr_zero(t)]|=rbit(j);
    for(int i=0;i<N;i++){r[i]=popcount(homes[i]);assert(1<=r[i]&&r[i]<=5);}
    assert(cin);
}
int main(int argc,char** argv){
    assert(argc==3);
    wings=stoi(argv[1]);N=stoi(argv[2]);X=N-1;start_axes=N-3;
    assert(1<=wings && wings<=2 && 27-wings<=N && N<=31-wings);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(cin>>a){
        records++;
        read_input();

        State root;
        if(!root.init())continue;
        conflicts(root);prepare(root);index_rows();
        solve(root,0);
        if(leaves)return 2;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"records "<<records<<" nodes "<<nodes<<" rows "<<n_rows<<" leaves "<<leaves<<'\n';
    return leaves?1:0;
}
