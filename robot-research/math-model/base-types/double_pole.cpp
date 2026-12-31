// 056v. Two nonorthogonal high rays in an adapted frame.
// The transversal and projection searches follow high_frame.cpp.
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
constexpr int Limit=22;
int cyclic(int i){return i%3+1;}
int N,n;
int start_axes,kind;
int axis[4];
#include <log_order.hpp>

using RaySet=uint32_t;
RaySet rbit(int i){return RaySet(1)<<i;}
const int W=4;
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
RaySet homes[30], octant[4],high;
RaySet active[4], more[4], most[4];
bool signok(int i,int x){return colour[x]==0||colour[x]==i;}

// Interiors before n, signed plane normals before start_axes, then axes.
struct Base{
    int slot[3], side[3], missing;
};
Base context[12];
// A side count is clipped at two. Index 3*lo+hi stores its
// present lower bound and possible final upper bound. Pay for
// each extra unit used and the remaining Rule B requirement.
int bound[9][9][9];
void bounds(){
    for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){
        int ans=100;
        for(int i=a/3;i<=a%3;i++)for(int j=b/3;j<=b%3;j++)for(int k=c/3;k<=c%3;k++){
            int diff=i+j+k-a/3-b/3-c/3;
            int one=(i==1)+(j==1)+(k==1);
            int need=(!i||!j||!k)?4:one>=2?3:one?2:0;
            ans=min(ans,diff+need);
        }
        bound[a][b][c]=ans;
    }
}
struct State{
    // Reserve a second extra at private rays whose only current
    // extra neighbour has a high neighbour. Axes are already final.
    bool degrees()const{
        int add[30],avail[30],m0[30];
        for(int x=0;x<N;x++){
            add[x]=r[x]==1 && m[x]==1 && (adj[countr_zero(added[x])]&high) ? 1:0;
            m0[x]=max<int>(m[x],need[x])+add[x];
            avail[x]=x<start_axes?cap[x]-k[x]:0;
            if(add[x]>avail[x])return false;
        }
        for(const auto& B:context){
            int d=0,g=B.missing,a[3];
            for(int i=0;i<3;i++){
                int x=B.slot[i];
                d+=2*r[x]+m0[x];
                g-=k[x]+add[x];
                int s=m0[x]+B.side[i];
                a[i]=min(2,s)*3+min(2,s+avail[x]-add[x]);
            }
            if(d>N-12 || g<bound[a[0]][a[1]][a[2]])return false;
        }
        return true;
    }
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
        return u[i]==4 || crowded<=1;
    }

    // k includes a reservation for all additional neighbours needed
    // at this vertex. On an extra edge y contributes r[y] units.
    int after(int x,int y)const{return k[x]+r[y]-(m[x]<need[x]);}
    bool ok(Edge e)const{
        auto [x,y]=e;
        int a=after(x,y),b=after(y,x);
        if(a>cap[x]||b>cap[y]||a+b>8)return false;

        auto check=[&](int i,int j,int a,int b){
            if(r[i]!=1||m[i]>=1||need[i]>1)return true;
            if(adj[j]&high)return a+1<=cap[i]&&a+1+b<=8;
            return true;
        };
        if(!check(x,y,a,b)||!check(y,x,b,a))return false;
        if(adj[x]&adj[y])return false;
        for(RaySet t=adj[x];t;t&=t-1)
            if(adj[countr_zero(t)]&adj[y])return false;
        if(y<n)return logs.allowed(0,colour[x]^colour[y],x,y);
        if(x<n&&y<start_axes){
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
            cap[z]=min<int>(cap[z],8-a);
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
        return degrees()&&logs.ok();
    }
    bool init(){
        for(int i=1;i<=3;i++){
            if(u[i]<(axis[i]<0 ? 4 : 5))return false;
            if(most[i] && u[i]<=5)return false;
        }
        for(auto b:bases)for(RaySet t=b;t;t&=t-1){
            int x=countr_zero(t);
            adj[x]|=b&~rbit(x);
        }
        for(int x=0;x<N;x++){
            int z=0;
            k0[x]=0;
            for(RaySet t=adj[x];t;t&=t-1){
                int y=countr_zero(t);
                k0[x]+=r[y]-1;
                z+=(r[y]>1);
                if(n<=x && x<start_axes && n<=y && y<start_axes){
                    assert(plane[x]==plane[y] && mate[x]<0 && positive[x]!=positive[y]);
                    mate[x]=y;
                }
            }
            need[x]=(r[x]==1 || (r[x]==2 && z<=1));
            if(r[x]==3)need[x]=max(0,2-z);
            cap[x]=7-r[x];
            if(kind<=2 && r[x]==3)cap[x]=2;
            k[x]=k0[x]+need[x];
            if(k[x]>cap[x])return false;
        }
        for(int j=start_axes;j<N;j++)for(int i=n;i<j;i++)
            if((i>=start_axes || axis[plane[i]]==j) && !(adj[i]&rbit(j))){
                Edge e{i,j};
                if(!ok(e))return false;
                push(e);
            }
        // In case C only a second extra at the common normal
        // permits the second high ray to have k equal to three.
        if(kind==3){
            int h=axis[3];assert(h>=0);
            cap[n]=(m[h]>=2?3:2);
            if(k[n]>cap[n])return false;
        }
        logs.fill();
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(adj[x]&rbit(y)){
            int d=colour[x]^colour[y];
            assert(d);
            logs.edge(d,x,y);
        }
        for(int h=n;h<start_axes;h++){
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
Row incidence[30];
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
    for(auto& row:incidence)row={};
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
void solve(State h,int depth,int incoming=-1){
    nodes++;
    if(nodes%1000000==0)cerr<<"graphs "<<records<<" nodes "<<nodes<<" leaves "<<leaves<<'\n';
    Row best;
    auto& next=active_rows[depth+1];
    int minimum=MAXE+1;
    next.clear();
    auto filter=[&](Row choices){
        int n=choices.size();
        if(!n)return false;
        if(n<minimum){minimum=n;best=choices;}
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
    for(int v:active_rows[depth]){
        // Parent lists already omit every hit row except those
        // covered by the most recently added edge.
        auto& row=rows[v];
        if(incoming>=0 && row.has(incoming))continue;
        if(!filter(row&h.open))return;
        next.push_back(v);
    }
    for(int x=0;x<N;x++)if(r[x]==1 && h.m[x]==1 && (h.adj[countr_zero(h.added[x])]&high)){
        if(!filter(incidence[x]&h.open))return;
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
        int e=best.take();
        State c=h;
        if(c.take(e))solve(c,depth+1,e);
        h.open.drop(e);
    }
}

void read_input(){
    string c;
    cin>>kind>>n>>start_axes>>c;
    assert(1<=kind&&kind<=4 && 14<=n&&n<=Limit&&int(c.size())==n&&29<=N&&N<=30);
    assert(n<start_axes&&start_axes<N);
    for(auto& x:octant)x=0;
    for(auto& x:axis)x=-1;
    for(int x=0;x<N;x++){
        homes[x]=0;
        mate[x]=-1;
        plane[x]=0;
        if(x<n){colour[x]=c[x]-'0';octant[colour[x]]|=rbit(x);}
        else {
            int v; cin>>v; assert(cin);
            if(x<start_axes){
                plane[x]=abs(v);positive[x]=(v>0);
                assert(1<=abs(v)&&abs(v)<=3);
            }else{
                assert(1<=v&&v<=3 && axis[v]<0);
                axis[v]=x;
            }
        }
    }
    for(int j=0;j<12;j++){
        bases[j]=0;
        for(int i=0;i<3;i++){
            int x;
            cin>>x;assert(cin&&x>=0&&x<N);
            bases[j]|=rbit(x);
            homes[x]|=rbit(j);
        }
        assert(popcount(bases[j])==3);
    }
    high=0;
    for(int x=0;x<N;x++){
        r[x]=popcount(homes[x]);assert(1<=r[x]&&r[x]<=3);
        if(r[x]==3)high|=rbit(x);
    }
    for(int j=0;j<12;j++){
        Base& C=context[j]; C.missing=11;
        int i=0;
        for(RaySet t=bases[j];t;t&=t-1){
            int x=C.slot[i]=countr_zero(t);
            C.missing+=r[x]-1;
            C.side[i]=0;
            for(RaySet f=homes[x]&~rbit(j);f;f&=f-1){
                for(RaySet q=bases[countr_zero(f)]&~rbit(x);q;q&=q-1)
                    C.side[i]+=r[countr_zero(q)]>=2;
            }
            ++i;
        }
    }
    assert(popcount(high)==2 && r[axis[1]]==3 && r[n]==3);
    for(int i=1;i<=3;i++){
        active[i]=more[i]=most[i]=0;u[i]=0;
        RaySet forbidden=(rbit(N)-1)&~(rbit(start_axes)-1);
        for(int y=n;y<start_axes;y++)if(plane[y]==i)forbidden|=rbit(y);
        for(auto b:bases)if(!(b&forbidden)){
            ++u[i];
            RaySet v=b&(rbit(n)-1);
            most[i]|=v&more[i];
            more[i]|=v&active[i];
            active[i]|=v;
        }
    }
}

int main(){
    bounds();
    while(cin>>N){
        records++;
        read_input();
        State root;
        if(!root.init()||!root.degrees())continue;
        conflicts(root);prepare(root);
        solve(root,0);
        if(leaves)return 2;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"records "<<records<<" nodes "<<nodes<<" rows "<<n_rows<<" leaves "<<leaves<<'\n';
}
