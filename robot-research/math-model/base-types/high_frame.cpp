// Seven residual bases after deleting a frame of multiplicity seven.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <numeric>
using namespace std;
using Mask=uint64_t;
Mask bit(int i){return Mask(1)<<i;}
constexpr int Limit=19;
int cyclic(int i){return i%3+1;}
int N,n;
// If a plane has no side, B can be omitted. This option is
// used only in the companion (3,2,2) case, never in 056n.
bool fewer;
#include <log_order.hpp>

using RaySet=uint32_t;
RaySet rbit(int i){return RaySet(1)<<i;}
const int W=5;
constexpr int MAXE=W*64;
struct Row{
    Mask w[W]{};
    bool empty()const{Mask u=0;for(auto a:w)u|=a;return !u;}
    int size()const{int s=0;for(auto a:w)s+=popcount(a);return s;}
    bool has(int i)const{return w[i>>6]&bit(i&63);}
    void add(int i){w[i>>6]|=bit(i&63);}
    void drop(int i){w[i>>6]&=~bit(i&63);}
    Row operator&(Row u)const{for(int j=0;j<W;j++)u.w[j]&=w[j];return u;}
    void unite(const Row& u){for(int j=0;j<W;j++)w[j]|=u.w[j];}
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
array<RaySet,12> bases;
int colour[30],r[30],k0[30],plane[30],mate[30],positive[30],u[4],need[30];
RaySet homes[30], octant[4];
RaySet active[4], more[4], most[4];
bool signok(int i,int x){return colour[x]==0||colour[x]==i;}

// Bits < n identify interiors. The next eight positions are the
// four paired groups in coordinate planes. Then come unpaired
// normals and the three axes at indices N-3,N-2,N-1.
struct State{
    LogOrder logs;
    RaySet adj[30]{}, added[30]{};
    unsigned char k[30]{},m[30]{},cap[30]{};
    Row selected, open;
    // Occurrences in untouched bases, grouped by the plane
    // normal or its perpendicular mate. A vertex occurring in a
    // side and an untouched base contributes once, in that base.
    bool group(int h,RaySet extra=0)const{
        int i=plane[h];
        RaySet a=(adj[h]|extra|(mate[h]<0?0:adj[mate[h]]))&active[i];
        auto weight=[&](RaySet b){
            return popcount(b)+popcount(b&more[i])+popcount(b&most[i]);
        };
        if(mate[h]<0)return weight(a)<=u[i]-4;
        if(weight(a)>u[i])return false;
        int crowded=0;
        for(auto c:octant){
            int d=weight(c&a);
            if(d>u[i]-3)return false;
            crowded+=(d==u[i]-3);
        }
        return crowded<=1;
    }

    // k includes a reservation for all additional neighbours needed
    // at this vertex. On an extra edge y contributes r[y] units.
    int after(int x,int y)const{return k[x]+r[y]-(m[x]<need[x]);}
    bool ok(Edge e)const{
        auto [x,y]=e;
        int a=after(x,y),b=after(y,x);
        if(a>cap[x]||b>cap[y]||a+b>limit(x,y))return false;
        if(adj[x]&adj[y])return false;
        for(RaySet t=adj[x];t;t&=t-1)
            if(adj[countr_zero(t)]&adj[y])return false;
        if(y<n)return logs.allowed(0,colour[x]^colour[y],x,y);
        if(x<n&&y<N-3){
            if(!group(y,rbit(x)))return false;
            RaySet w=adj[y]|(mate[y]<0?0:adj[mate[y]]);
            w&=rbit(n)-1;
            if(w){
                int z=countr_zero(w);
                return logs.allowed(plane[y],colour[x]^colour[z],x,z);
            }
        }
        return true;
    }
    void increase(int x,int y){
        int a=after(x,y);
        added[x]|=rbit(y);
        adj[x]|=rbit(y);
        ++m[x];
        k[x]=a;
        for(RaySet t=added[x];t;t&=t-1){
            int z=countr_zero(t);
            cap[z]=min<int>(cap[z],limit(x,z)-a);
        }
    }
    void push(Edge e){
        increase(e.x,e.y);increase(e.y,e.x);
    }
    bool take(int j){
        auto [x,y]=edges[j];
        open.drop(j);selected.add(j);
        if(y<n)logs.edge(colour[x]^colour[y],x,y);
        else{
            RaySet w=adj[y]|(mate[y]<0?0:adj[mate[y]]);
            w&=rbit(n)-1;
            if(w){
                int z=countr_zero(w);
                logs.merge(plane[y],colour[x]^colour[z],x,z);
            }
        }
        push(edges[j]);
        return logs.ok();
    }
    int limit(int x,int y)const{return 8-(fewer && x<n && y<n);}
    bool init(){
        fewer=(u[1]==7||u[2]==7||u[3]==7);
        for(int x=0;x<N;x++){
            k0[x]=0;
            need[x]=(r[x]==1);
            cap[x]=7-r[x]-(fewer && x<n);
        }
        for(auto b:bases)for(RaySet t=b;t;t&=t-1){
            int x=countr_zero(t);
            adj[x]|=b&~rbit(x);
        }
        for(int x=0;x<N;x++)for(RaySet t=adj[x];t;t&=t-1)k0[x]+=r[countr_zero(t)]-1;

        if(fewer)for(int x=0;x<N-3;x++)if(r[x]==2){
            int z=k0[x]-popcount(adj[x]&~(rbit(N-3)-1));
            need[x]=max(need[x],2-z);
        }
        for(int h=n+8;h<N-3;h++){
            int i=plane[h];
            bool demand=false;
            for(int j=1;j<=3;j++)if(i!=j && r[N-4+j]==3)demand=true;
            // Delete the side or sides and clear their private mates.
            if(demand && (r[h]==1 || !k0[h]))need[h]=2;
        }
        for(int x=0;x<N;x++){
            k[x]=k0[x]+need[x];
            if(k[x]>cap[x])return false;
        }
        for(int h=n+8;h<N-3;h++){
            Edge e{h,N-4+plane[h]};
            if(!ok(e))return false;
            push(e);
        }
        logs.fill();
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(adj[x]&rbit(y)){
            int d=colour[x]^colour[y];
            assert(d);
            logs.edge(d,x,y);
        }
        for(int h=n;h<N-3;h++){
            if(!group(h))return false;
            if(mate[h]>=0&&mate[h]<h)continue;
            RaySet all=adj[h]|(mate[h]<0?0:adj[mate[h]]);
            all&=rbit(n)-1;
            if(!all)continue;
            int x=countr_zero(all);
            for(RaySet t=all&(all-1);t;t&=t-1){
                int y=countr_zero(t);
                logs.merge(plane[h],colour[x]^colour[y],x,y);
            }
        }
        if(!logs.ok())return false;
        count_edges=0;
        for(auto& row:idx)for(auto& x:row)x=-1;
        for(int x=0;x<n;x++)for(int y=x+1;y<N-3;y++){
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
vector<int> active_rows[MAXE+2];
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
    Row incidence[30];
    for(int j=0;j<count_edges;j++){
        incidence[edges[j].x].add(j);
        incidence[edges[j].y].add(j);
    }
    for(int x=0;x<N;x++)if(need[x]>h.m[x]){
        if(need[x]==h.m[x]+1 || incidence[x].empty())rows.push_back(incidence[x]);
        else{
            assert(need[x]==h.m[x]+2);
            Row t=incidence[x];
            while(!t.empty()){
                Row a=incidence[x];
                a.drop(t.take());
                rows.push_back(a);
            }
        }
    }
}
void prepare(const State& h){
    rows.clear();
    lower(h);
    enumerate(h,rbit(12)-1,0,0,Row{});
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
    active_rows[0].resize(rows.size());
    iota(active_rows[0].begin(),active_rows[0].end(),0);
    n_rows+=rows.size();
}

// Choose a shortest unhit row after rejecting impossible pairs.
void solve(State h,int depth){
    nodes++;
    if(nodes%1000000==0)cerr<<"graphs "<<records<<" nodes "<<nodes<<" leaves "<<leaves<<'\n';
    Row known,best;
    auto& next=active_rows[depth+1];
    int minimum=MAXE+1;
    next.clear();
    for(int v:active_rows[depth]){
        auto& row=rows[v];
        if(!(row&h.selected).empty())continue;
        Row options=row&h.open;
        if(options.empty())return;
        next.push_back(v);
        if((options&known).size()>=minimum)continue;
        Row test=options;
        for(int j=0;j<W;j++)test.w[j]&=~known.w[j];
        while(!test.empty()){
            int e=test.take();
            if(h.ok(edges[e]))known.add(e);
            else {h.open.drop(e);options.drop(e);}
        }
        if(options.empty())return;
        if(options.size()<minimum){minimum=options.size();best=options;}
    }
    if(best.empty()){
        leaves++;
        cout<<"unresolved "<<records;
        for(int x=0;x<N;x++)cout<<" "<<h.adj[x];
        cout<<endl;
        return;
    }
    while(!best.empty()){
        int e=best.take();
        State c=h;
        if(c.take(e))solve(c,depth+1);
        h.open.drop(e);
    }
}

void read_input(){
    string c;
    cin>>n>>c;
    assert(14<=n&&n<=Limit&&int(c.size())==n&&25<=N&&N<=30);
    for(auto& x:octant)x=0;
    for(int x=0;x<N;x++){
        homes[x]=0;
        mate[x]=-1;
        plane[x]=0;
        if(x<n){colour[x]=c[x]-'0';octant[colour[x]]|=rbit(x);}
    }
    for(int i=1;i<=3;i++)u[i]=7;
    int a[12][3]{};
    for(int j=0;j<12;j++){
        bases[j]=0;
        for(int& x:a[j]){
            cin>>x;assert(cin&&x>=0&&x<N);
            bases[j]|=rbit(x);
            homes[x]|=rbit(j);
        }
        assert(popcount(bases[j])==3);
        auto [x,y,z]=a[j];
        if(j>=1&&j<=4){
            int i=x-N+4;
            assert(1<=i&&i<=3&&y==n+2*(j-1)&&z==y+1);
            plane[y]=plane[z]=i;
            mate[y]=z;mate[z]=y;
            positive[y]=0;positive[z]=1;
        }else if(j>=5&&z>=n){
            int i=colour[x]^colour[y];assert(i);
            --u[i];
            if(plane[z]){
                assert(plane[z]==i && positive[z]==signok(i,x));
            }else{
                plane[z]=i;positive[z]=signok(i,x);
            }
        }
    }
    for(int x=0;x<N;x++){r[x]=popcount(homes[x]);assert(1<=r[x]&&r[x]<=3);}
    for(int i=1;i<=3;i++){
        assert(5<=u[i]&&u[i]<=7);
        active[i]=more[i]=most[i]=0;
        for(int j=5;j<12;j++){
            if(a[j][2]>=n&&plane[a[j][2]]==i)continue;
            RaySet v=bases[j]&(rbit(n)-1);
            most[i]|=v&more[i];
            more[i]|=v&active[i];
            active[i]|=v;
        }
    }
}

int main(){
    while(cin>>N){
        records++;
        read_input();
        State root;
        if(!root.init())continue;
        prepare(root);
        solve(root,0);
        if(leaves)return 2;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"records "<<records<<" nodes "<<nodes<<" rows "<<n_rows<<" leaves "<<leaves<<'\n';
}
