// Contact search for the rectangular box alternative in 101h.
// Input comes from box_frames.py. Build with build_box.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using namespace std;
using RaySet=unsigned;
using Mask=unsigned;
Mask bit(int i){return Mask(1)<<i;}
Mask rbit(int i){return bit(i);}
int low(Mask x){return countr_zero(x);}
#include <box_signs.hpp>

constexpr int W=7,MAXE=64*W;
struct Row{
    uint64_t w[W]{};
    bool empty()const{for(auto a:w)if(a)return false;return true;}
    int size()const{int s=0;for(auto a:w)s+=popcount(a);return s;}
    void add(int i){w[i/64]|=uint64_t(1)<<(i%64);}
    void drop(int i){w[i/64]&=~(uint64_t(1)<<(i%64));}
    int take(){
        for(int j=0;j<W;j++)if(w[j]){
            int k=countr_zero(w[j]);w[j]&=w[j]-1;return j*64+k;
        }
        assert(false);return -1;
    }
};
struct Edge{int x,y;};
Edge edges[MAXE];
int idx[30][30];
long long records=0,nodes=0,leaves=0,n_rows=0;
int N, NT, r[30];
// 092 uses a reservation array. Here all lower bounds are zero.
constexpr int need[30]{};
vector<RaySet> bases;
RaySet homes[30], fixed_edges[30], forbid[30];

struct Base{
    int slot[3], side[3], missing;
};
Base context[30];
// As in 092, for each slot store lower and upper side counts clipped
// at two. Charge every increase from the lower count to Rule B.
int bound[9][9][9];
void bounds(){
    for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){
        int ans=100;
        for(int i=a/3;i<=a%3;i++)for(int j=b/3;j<=b%3;j++)for(int k=c/3;k<=c%3;k++){
            int diff=i+j+k-a/3-b/3-c/3;
            int one=(i==1)+(j==1)+(k==1);
            int extra=(!i||!j||!k)?4:one>=2?3:one?2:0;
            ans=min(ans,diff+extra);
        }
        bound[a][b][c]=ans;
    }
}

struct State{
    RaySet adj[30]{}, added[30]{};
    int k[30]{},m[30]{},cap[30]{};
    Row open;

    bool degrees()const{
        int d[30],avail[30];
        for(int x=0;x<N;x++){
            d[x]=2*r[x]+m[x];
            if(d[x]>N-20)return false;
            avail[x]=cap[x]-k[x];
            if(avail[x]<0)return false;
            for(RaySet t=added[x]&(bit(x)-1);t;t&=t-1)
                if(d[x]+d[low(t)]>N-15)return false;
        }
        for(int j=0;j<NT;++j){
            const auto& B=context[j];
            int deg=0,g=B.missing,a[3];
            for(int i=0;i<3;i++){
                int x=B.slot[i];
                deg+=d[x];
                g-=k[x];
                int s=m[x]+B.side[i];
                a[i]=min(2,s)*3+min(2,s+avail[x]);
            }
            if(deg>N-12 || g<bound[a[0]][a[1]][a[2]])return false;
        }
        return true;
    }

    int after(int x,int y)const{return k[x]+r[y];}
    bool ok(Edge e)const{
        auto [x,y]=e;
        if(r[x]+r[y]>NT-9)return false;
        int a=after(x,y),b=after(y,x);
        if(a>cap[x]||b>cap[y]||a+b>NT-4)return false;
        if(2*(r[x]+r[y])+m[x]+m[y]+2>N-15)return false;
        if(adj[x]&adj[y])return false;
        for(RaySet t=adj[x];t;t&=t-1)
            if(adj[low(t)]&adj[y])return false;
        return true;
    }
    void increase(int x,int y){
        k[x]=after(x,y);
        added[x]|=bit(y);
        adj[x]|=bit(y);
        ++m[x];
        for(RaySet t=added[x];t;t&=t-1){
            int z=low(t);
            cap[z]=min(cap[z],NT-4-k[x]);
        }
    }
    void push(Edge e){
        increase(e.x,e.y);increase(e.y,e.x);
    }

    bool init(){
        for(auto b:bases)for(RaySet t=b;t;t&=t-1){
            int x=low(t);
            adj[x]|=b&~bit(x);
        }
        for(int x=0;x<N;x++){
            if(r[x]>NT-11)return false;
            for(RaySet t=adj[x];t;t&=t-1){
                int y=low(t);
                k[x]+=r[y]-1;
            }
            cap[x]=NT-6-r[x];
            if(k[x]>cap[x] || adj[x]&forbid[x])return false;
        }
        int triangles=0;
        for(int x=0;x<N;x++)for(int y=0;y<x;y++){
            int t=popcount(adj[x]&adj[y]);
            if(t>1)return false;
            if(adj[x]&bit(y))triangles+=t;
        }
        if(triangles!=3*NT)return false;
        for(int y=0;y<N;y++)for(auto t=fixed_edges[y]&(bit(y)-1)&~adj[y];t;t&=t-1){
            int x=low(t);
            if((forbid[x]&bit(y)) || !ok({x,y}))return false;
            push({x,y});
        }
        if(!degrees())return false;
        int count=0;
        for(int x=0;x<N;x++)for(int y=x+1;y<N;y++)if(!((adj[x]|forbid[x])&bit(y))){
            Edge e{x,y};
            if(!ok(e))continue;
            int j=count++;
            assert(j<MAXE);
            idx[x][y]=idx[y][x]=j;
            edges[j]=e;
            open.add(j);
        }
        return true;
    }
};

#include <box_choices.hpp>

void solve(State h,int depth){
    ++nodes;
    if(nodes%2000000==0)
        cerr<<"progress "<<records<<" nodes "<<nodes<<endl;
    Choice q;
    if(!q.find(h,depth))return;
    if(q.row.empty()){
        ++leaves;
        cout<<"unresolved "<<records;
        for(int x=0;x<N;x++)cout<<" "<<h.adj[x];
        cout<<endl;
        return;
    }
    ++n_rows;
    while(!q.row.empty()){
        int e=q.row.take();
        State c=h;
        c.open.drop(e);
        c.push(edges[e]);
        auto point=signs.p;
        if(c.degrees() && signs.extend(edges[e].x,edges[e].y,h.adj))
            solve(c,depth+1);
        signs.rollback(point);
        h.open.drop(e);
    }
}

bool read_input(){
    cin>>NT;
    assert(26<=N && N<=30 && 15<=NT && NT<=24);
    bases.resize(NT);
    for(int x=0;x<N;++x)homes[x]=0;
    for(int j=0;j<NT;++j){
        cin>>bases[j];
        assert(popcount(bases[j])==3 && (bases[j]>>N)==0);
        for(auto b=bases[j];b;b&=b-1)homes[low(b)]|=bit(j);
    }
    for(int x=0;x<N;x++)cin>>fixed_edges[x];
    for(int x=0;x<N;x++)cin>>forbid[x];
    assert(cin);
    for(int x=0;x<N;x++){
        r[x]=popcount(homes[x]);
        assert(r[x]>=1);
    }
    for(int j=0;j<NT;j++){
        Base& C=context[j]; C.missing=NT-1;
        int i=0;
        for(RaySet t=bases[j];t;t&=t-1){
            int x=C.slot[i]=low(t);
            C.missing+=r[x]-1;
            C.side[i]=0;
            for(RaySet f=homes[x]&~bit(j);f;f&=f-1){
                for(RaySet q=bases[low(f)]&~bit(x);q;q&=q-1)
                    C.side[i]+=r[low(q)]>=2;
            }
            ++i;
        }
    }

    // Reserved columns 1,2,3 hold the overlap signs. Column 4 is zero.
    // The following columns are the unknown signs of the marked slots.
    signs.rollback({});
    int m,k,t;cin>>m>>k>>t;
    assert(cin && m>=4 && m<=32);
    signs.p.count=m;
    bool good=signs.impose(4,0,0,0,0);
    for(int i=0;i<k;i++){
        int x,y,a,f;cin>>x>>y>>a>>f;
        assert(cin && 0<=x && x<y && y<N && 1<=a && a<=m);
        int h=x*30+y;assert(!signs.value[h].a);
        signs.value[h]={a,0,f};signs.fresh[signs.p.paths++]=h;
    }
    for(int i=0;i<t;i++){
        int a,b,c,d,f;cin>>a>>b>>c>>d>>f;
        assert(cin && max({a,b,c,d})<=m);
        good&=signs.impose(a,b,c,d,f);
    }
    return good;
}
}

int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    bounds();
    while(cin>>N){
        records++;
        State root;
        if(!read_input()||!root.init()||!signs.start(root.adj,N))continue;
        solve(root,0);
        if(leaves)return 2;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"records "<<records<<" nodes "<<nodes<<" rows "<<n_rows
        <<" leaves "<<leaves<<'\n';
}
