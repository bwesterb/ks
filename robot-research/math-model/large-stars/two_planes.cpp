// 057zm. Nine rays nonorthogonal to both centres X and Y.
// DEG is d(X). AXIS records presence of their common perpendicular h.
#include <algorithm>
#include <bitset>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;
using B=uint32_t;
using List=uint64_t;
#ifndef DEG
#define DEG 10
#endif
#ifndef AXIS
#define AXIS 1
#endif
static_assert((DEG==10 || DEG==11) && (AXIS==0 || AXIS==1));
constexpr int nx=DEG-AXIS,ny=19-AXIS-nx;
constexpr B bit(int i){return B(1)<<i;}
int low(B f){return countr_zero(f);}
constexpr B F=bit(9)-1;
// All tests retaining Y and dropping prescribed numbers of its leaves.
// One bit per deletion. A wing is dropped if either end was deleted.
template<int L>
struct Deletions{
    using Word=bitset<(L==8?8:L==9?84:L==10?210:462)>;
    Word dropLeaf[L],dropWing[6],every;
    Deletions(){
        int k=0;
        for(B f=0;f<bit(L);f++)if(popcount(f)==(L==8?1:L-6)){
            every.set(k);
            for(int i=0;i<L;i++)if(f&bit(i)){
                dropLeaf[i].set(k);dropWing[i/2].set(k);
            }
            k++;
        }
        assert(every.all());
    }
};
struct Graph{
    B g[9],inside;
    vector<B>tri,edges,trans;
    void prepare(){
        inside=0;tri.clear();edges.clear();trans.clear();
        for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)if(bit(j)&g[i]){
            B pair=bit(i)|bit(j),c=g[i]&g[j];
            if(!c)edges.push_back(pair);
            else if(low(c)>j){tri.push_back(pair|c);inside|=pair|c;}
        }
        for(B u=0;u<=F;u++){
            bool ok=true;
            for(B f=u;f;f&=f-1)if(u&g[low(f)]){ok=false;break;}
            if(ok)for(B b:tri)if(!(u&b)){ok=false;break;}
            if(ok)trans.push_back(u);
        }
    }
    bool meets(B u,B fields)const{
        for(B v=fields;v;v&=v-1)if(!(u&edges[low(v)]))return false;
        return true;
    }
    // A marked edge xy forces strictly smaller squared projection
    // at every other neighbour of x than at y, and vice versa.
    bool dag(B marks)const{
        B adj[9]{};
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
};
Graph graph;
// Slots 0 through 2*wings-1 are paired consecutively. If delta
// holds, the last slot is paired with h. All others are unpaired.
struct Side{
    B label[11]{};
    int delta,wings;
    int r()const{return delta+wings;}
};
long long maps=0,passed=0;
struct Mark{
    B x,y,h,s;
    int R,dx,dy;
};
// Assume X=1. Allocate the neighbours in F of each Y-leaf.
// There are L leaves. Slot value 9 denotes the empty group.
// The same routine with centres exchanged handles Y=1.
template<int L>
struct Groups{
    constexpr static int cap=14-AXIS-L;
    constexpr static int required=L==8 ? 8:7;
    B marked,s,h;
    int R,dx,dy;
    B choices[64];
    int nc;
    B atoms[9],group[9]{},blocked[9]{};
    int natoms,n;
    int load[10]{},hits[10]{};
    List zero[10],one[10],all;
    int slot[11];
    Side map;
    vector<Side> reps;
    // Dropping a leaf at L=8 or all but six leaves at L=9,10,11
    // must restore colourability on the remaining active rays.
    bool deletion()const{
        using Word=typename Deletions<L>::Word;
        static const Deletions<L> d;
        Word ok;
        for(int u=0;u<nc;u++){
            Word Y1=d.every, Y0=d.every;
            List bitu=List(1)<<u;
            int z0=0,z1=0;
            for(int i=0;i<L;i++){
                int j=slot[i];
                if(zero[j]&bitu)z0|=bit(i);
                else Y1&=d.dropLeaf[i];
                if(one[j]&bitu)z1|=bit(i);
                else if(!(z0&bit(i))||(i==L-1&&dy))Y0&=d.dropLeaf[i];
            }
            for(int i=0;i<2*map.wings;i+=2)
                if(!((z0&bit(i))&&(z1&bit(i+1)))&&!((z1&bit(i))&&(z0&bit(i+1))))
                    Y0&=d.dropWing[i/2];
            ok|=Y1|Y0;
            if(ok==d.every)return true;
        }
        return false;
    }
    // Pair off the remaining groups. Empty slots are indistinguishable.
    // ok lists the choices on F still feasible with X=1, Y=0.
    void match(B t,int i,List ok){
        int left=2*map.wings-i;
        if(popcount(t)>left)return;
        if(!t){
            if(ok)return;
            ++maps;
            while(i<2*map.wings)slot[i++]=9;
            if(!deletion())return;
            ++passed;
            for(int i=0;i<L;i++)map.label[i]=slot[i]==9?0:group[slot[i]];
            reps.push_back(map);
            return;
        }
        int j=low(t);t^=bit(j);slot[i]=j;
        if(load[j]<=cap){
            slot[i+1]=9;
            match(t,i+2,ok&(one[j]|zero[j]));
        }
        for(B f=t;f;f&=f-1){
            int k=low(f);
            if(load[j]+load[k]>cap|| (blocked[j]&group[k]))continue;
            slot[i+1]=k;
            match(t^bit(k),i+2,ok&((one[j]&zero[k])|(one[k]&zero[j])));
        }
    }
    // Assign the unpaired leaves. Groups outside permit cover no
    // basis at their leaf. free bounds how many leaves may be deleted.
    void aux(B t,B permit,B left,int count,int free,List ok){
        if(free<0)return;
        if(!count){match(t,0,ok);return;}
        if(popcount(left&permit)+free<count)return;
        int i=2*map.wings+count-1;
        if(count<=free){
            for(int j=0;j<count;j++)slot[i-j]=9;
            match(t,0,ok);
        }
        for(;left;left&=left-1){
            int j=low(left);
            if(load[j]>cap)continue;
            slot[i]=j;
            aux(t^bit(j),permit,left&(left-1),count-1,free-!(permit&bit(j)),ok&(one[j]|zero[j]));
        }
    }
    void allocate(B t,B permit,List ok){
        int free=L-8-(dy&&slot[L-1]==9);
        if(free<0)return;
        for(int l=0;2*l<=L-dy;l++){
            int count=L-dy-2*l;
            if(popcount(permit)+free<count)continue;
            map.wings=l;
            aux(t,permit,t,count,free,ok);
        }
    }
    // one and zero record the choices on F compatible with that
    // value of a group leaf, before imposing its wing and h.
    void placement(){
        B permit=0;
        for(int i=0;i<n;i++){
            B c=group[i],sing=s&c;
            load[i]=popcount(c)+bool(sing);
            hits[i]=0;B paired=0;
            for(B d=marked;d;d&=d-1){
                B e=graph.edges[low(d)];
                if(c&e){++hits[i];paired|=e;}
            }
            if(sing|paired)permit|=bit(i);
            one[i]=zero[i]=0;
            for(int j=0;j<nc;j++){
                if(!(c&choices[j]))one[i]|=List(1)<<j;
                if((choices[j]&sing)==sing&&popcount(choices[j]&paired)==hits[i])
                    zero[i]|=List(1)<<j;
            }
        }
        B t=bit(n)-1;
        if(!dy){allocate(t,permit,all);return;}
        slot[L-1]=9;
        allocate(t,permit,all);
        for(B f=t;f;f&=f-1){
            int i=low(f);
            if(group[i]&s||hits[i]>R-6)continue;
            // Degree of Y=L+1, degree at h at least 2+dx+dy
            // plus two for a basis at h not through a centre.
            if(L+1+2+dx+dy+2*bool(h)+2+load[i]>18)continue;
            slot[L-1]=i;
            allocate(t^bit(i),permit&~bit(i),one[i]);
        }
    }
    // Atoms are marked pairs or individual vertices. All members
    // of an atom use one label. A singleton atom may also lack one.
    void partition(int at,int k){
        if(k+natoms-at<required||k>L)return;
        if(at==natoms){n=k;placement();return;}
        B c=atoms[at],nb=0;
        for(B f=c;f;f&=f-1)nb|=graph.g[low(f)];
        for(int i=0;i<=k;i++){
            B m=group[i];
            if((m&s)&&(c&s))continue;
            if((blocked[i]&nb)||(m&nb))continue;
            group[i]|=c;blocked[i]|=nb;
            partition(at+1,k+(i==k));
            group[i]=m;blocked[i]&=~nb;
        }
        if(popcount(c)==1&&!(c&s)&&popcount(nb)>1)partition(at+1,k);
    }
    void prepare(Mark a){
        marked=a.y;h=a.h;s=a.s;R=a.R;dx=a.dx;dy=a.dy;map.delta=dy;
        natoms=nc=0;B used=0;
        for(B f=marked;f;f&=f-1){
            B m=graph.edges[low(f)];used|=m;atoms[natoms++]=m;
        }
        if(h)used|=graph.edges[low(h)];
        for(B f=F&~used;f;f&=f-1)atoms[natoms++]=bit(low(f));
        for(B u:graph.trans)if(graph.meets(u,a.x|h)){
            assert(nc<63);
            choices[nc++]=u;
        }
        assert(nc<64);
        if(!nc)return;
        all=(List(1)<<nc)-1;
        one[9]=zero[9]=all;
        partition(0,0);
    }
};
long long inputs=0,tried=0,frames=0;
constexpr int Xc=9,Yc=10,Hc=11,LX=11+AXIS,LY=LX+nx;
constexpr B xl=(bit(nx)-1)<<LX,yl=(bit(ny)-1)<<LY;
long long starts=0,graphs=0,visits=0,checked=0,leaves=0;
// All bases are now known. Only a partial matching of additional
// perpendicularities between the two sets of leaves is undetermined.
struct Contacts{
    int T;
    int r[30]{};
    B contexts[30]{},home[30]{};
    struct GraphState{
        B adj[30]{},pos[30]{};
        void edge(int x,int y){
            adj[x]|=bit(y);
            adj[y]|=bit(x);
        }
        bool can_add(int x,int y)const{
            if(adj[x]&adj[y])return false;
            for(B t=adj[x];t;t&=t-1)
                if(adj[low(t)]&adj[y])return false;
            return true;
        }
    };
    void insert(B b){
        assert(T<30);
        contexts[T]=b;
        for(B f=b;f;f&=f-1){
            int i=low(f);
            home[i]|=bit(T);
            ++r[i];
        }
        ++T;
    }
    bool prepare(const GraphState& h,int size){
        T=0;
        for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
            B c=h.adj[i]&h.adj[j];
            if(popcount(c)>1)return false;
            if(c && (h.adj[i]&bit(j)) && low(c)>j)insert(c|bit(i)|bit(j));
        }
        if(T!=size)return false;
        for(int i=0;i<9;i++)if(!r[i]||popcount(h.adj[i])<3)return false;
        return true;
    }
    bool valid(const GraphState& h)const{
        int d[30],k[30];
        for(int i=0;i<30;i++){
            d[i]=popcount(h.adj[i]);
            if(d[i]>11)return false;
            k[i]=0;
            for(B f=h.adj[i];f;f&=f-1){
                int j=low(f);
                k[i]+=r[j]-bool(home[i]&home[j]);
                if(i>j&&!(home[i]&home[j]) && d[i]+d[j]>15)return false;
            }
            if(k[i]+r[i]>T-6)return false;
        }
        for(int i=0;i<30;i++)for(B f=h.adj[i]&((bit(i))-1);f;f&=f-1){
            int j=low(f);
            if(!(home[i]&home[j])&&k[i]+k[j]>T-4)return false;
        }
        for(int i=0;i<T;i++){
            int s=0,g=T-1;
            for(B f=contexts[i];f;f&=f-1){
                int j=low(f);s+=d[j];g+=r[j]-1-k[j];
            }
            if(s>18||g<0)return false;
        }
        return true;
    }
    struct Best{
        int cost=1000;
        B picked=0;
    };
    // Seek a current transversal with few available blockers.
    void find(const GraphState& h,Best& best,B rem,B chosen,B banned,int cost)const{
        if(cost>=best.cost)return;
        if(!rem){
            best.cost=cost;best.picked=chosen;return;
        }
        int n=4;B opts=0;
        for(B f=rem;f;f&=f-1){
            B v=contexts[low(f)]&~banned;
            int k=popcount(v);
            if(!k)return;
            if(k<n){n=k;opts=v;}
        }
        for(B t=opts;t;t&=t-1){
            int x=low(t);
            find(h,best,rem&~home[x],chosen|bit(x),banned|h.adj[x],
                 cost+popcount(h.pos[x]&chosen));
            if(!best.cost)return;
        }
    }
    void solve(GraphState h)const{
        ++visits;
        if(!valid(h))return;
        for(B a=xl;a;a&=a-1){
            int x=low(a);
            for(B b=h.pos[x];b;b&=b-1){
                int y=low(b);
                if((h.adj[x]&yl)||(h.adj[y]&xl)||!h.can_add(x,y)){
                    h.pos[x]&=~bit(y);h.pos[y]&=~bit(x);
                }
            }
        }
        Best best;
        find(h,best,bit(T)-1,0,bit(Xc)|bit(Yc),0);
        if(!best.cost)return;
        auto branch=[&](int x,int y){
            h.pos[x]&=~bit(y);h.pos[y]&=~bit(x);
            GraphState c=h;c.edge(x,y);
            solve(c);
        };
        if(best.picked){
            for(B a=best.picked&xl;a;a&=a-1){
                int x=low(a);
                for(B b=h.pos[x]&best.picked;b;b&=b-1)branch(x,low(b));
            }
        }else{
            ++checked;
            static cosine::Test ct;
            if(ct.refuted(30,h.adj,32))return;
            ++leaves;
            cout<<"unresolved "<<T;
            for(auto u:h.adj)cout<<" "<<u;
            cout<<endl;
        }
    }
};
// The nine free rays come first, then X,Y, h when present,
// all X-leaves and all Y-leaves. Add the compulsory cross pairs.
void joint(Mark a,const Side& X,const Side& Y){
    Contacts::GraphState h;
    for(int i=0;i<9;i++)h.adj[i]=graph.g[i];
    if(AXIS){h.edge(Xc,Hc);h.edge(Yc,Hc);}
    B unused=F;
    auto put=[&](const Side& side,int c,int offset,int len){
        for(int i=0;i<len;i++){
            h.edge(c,offset+i);
            if(i%2==0&&i<2*side.wings)h.edge(offset+i,offset+i+1);
            unused&=~side.label[i];
            for(B v=side.label[i];v;v&=v-1)h.edge(offset+i,low(v));
        }
        if(side.delta)h.edge(offset+len-1,Hc);
    };
    put(X,Xc,LX,nx);put(Y,Yc,LY,ny);
    for(B f=a.s;f;f&=f-1){
        int i=low(f);
        assert(popcount(h.adj[i]&xl)==1&&popcount(h.adj[i]&yl)==1);
        h.edge(low(h.adj[i]&xl),low(h.adj[i]&yl));
    }
    if(a.h){
        for(B f=graph.edges[low(a.h)];f;f&=f-1)h.edge(Hc,low(f));
        unused&=~graph.edges[low(a.h)];
    }
    // A and B have only h as a neighbour in the other star.
    for(int i=0;i<nx-X.delta;i++)for(int j=0;j<ny-Y.delta;j++){
        h.pos[LX+i]|=bit(LY+j);
        h.pos[LY+j]|=bit(LX+i);
    }
    // Only vertices not assigned a leaf on either side can touch h.
    if(!AXIS)unused=0;
    B add=unused;
    for(;;add=(add-1)&unused){
        if(!AXIS||popcount(h.adj[Hc])+popcount(add)<=6){
            auto c=h;
            for(B f=add;f;f&=f-1)c.edge(Hc,low(f));
            ++starts;
            Contacts p;
            if(p.prepare(c,a.R+X.r()+Y.r())){
                ++graphs;
                p.solve(c);
            }
        }
        if(!add)break;
    }
}
void examine(Mark a){
    ++inputs;
    Groups<ny> Y;
    Groups<nx> X;
    Y.prepare(a);
    if(Y.reps.empty())return;
    X.prepare({a.y,a.x,a.h,a.s,a.R,a.dy,a.dx});
    if(X.reps.empty())return;
    ++tried;
    frames+=X.reps.size()*Y.reps.size();
    for(auto& x:X.reps)for(auto& y:Y.reps)joint(a,x,y);
}
// x,y,h label marked edges, ux and uy their endpoints including
// the h edge on both sides. s records the singleton bases.
void emit(B x,B y,B h,B ux,B uy){
    int t=graph.tri.size();
    int p=popcount(x),q=popcount(y);
    if(t+min(p,q)<3||p+2*bool(h)>2||q+2*bool(h)>(ny==8?1:2))return;
    B can=F&~(ux|uy),opt=can&graph.inside,need=can&~graph.inside;
    int L=t+popcount(x|y|h);
    if(L+popcount(can)<7)return;
    if(!graph.dag(x|h)||!graph.dag(y|h))return;
    vector<B>good;
    for(B u:graph.trans)if(graph.meets(u,x|y|h))good.push_back(u);
    B w=opt;
    for(;;w=(w-1)&opt){
        B s=w|need;
        int R=L+popcount(s);
        if(R>=7){
            bool sat=false;
            for(B u:good)if((s&u)==s){sat=true;break;}
            if(!sat)for(int dx=0;dx<=AXIS;dx++)for(int dy=0;dy<=AXIS;dy++){

                if(t+p<4-dy||t+q<4-dx)continue;
                examine({x,y,h,s,R,dx,dy});
            }
        }
        if(!w)break;
    }
}
void solve(int i,B x,B y,B h,B ux,B uy){
    if(i<int(graph.edges.size())){
        solve(i+1,x,y,h,ux,uy);
        B z=graph.edges[i];
        if(!(ux&z))solve(i+1,x|bit(i),y,h,ux|z,uy);
        if(!(uy&z)&&(x||nx!=ny))solve(i+1,x,y|bit(i),h,ux,uy|z);
        if(AXIS&&!h&&!((ux|uy)&z))solve(i+1,x,y,bit(i),ux|z,uy|z);
        return;
    }
    emit(x,y,h,ux,uy);
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    int n=0;
    while(cin>>graph.g[0]){
        ++n;
        for(int i=1;i<9;i++)cin>>graph.g[i];
        assert(cin);
        graph.prepare();
        solve(0,0,0,0,0,0);
    }
    assert(cin.eof()&&n==879&&cout.good());
    cerr<<"degree "<<DEG<<" axis "<<AXIS<<" profiles "<<inputs
        <<" side maps "<<maps<<" passed "<<passed<<" both "<<tried
        <<" pairings "<<frames<<" h choices "<<starts<<" graphs "<<graphs
        <<" nodes "<<visits<<" intervals "<<checked<<" unresolved "<<leaves<<"\n";
    return leaves?2:0;
}
