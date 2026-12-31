// 057zq. Active selections at X, where Y and X are both present.
// There are NUM other rays nonorthogonal to both X and Y.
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

static_assert(NUM==8||NUM==9);
constexpr int n=NUM;
constexpr int minL=16-n;
constexpr B bit(int i){return B(1)<<i;}
int low(B f){return countr_zero(f);}
constexpr B F=bit(n)-1;
// Each bit denotes one deletion of leaves leaving sixteen active
// rays, including Y.
using Word=bitset<84>;
struct Deletions{
    Word dropLeaf[n]{},every=0;
    void init(int L){
        int k=0;
        for(B f=0;f<bit(L);f++)if(popcount(f)==L-minL+1){
            assert(k<84);
            Word z=Word(1)<<k++;
            every|=z;
            for(int i=0;i<L;i++)if(f&bit(i))dropLeaf[i]|=z;
        }
    }
} del[n+1];
struct Graph{
    B g[n],inside;
    vector<B>tri,edges,trans;
    void prepare(){
        inside=0;tri.clear();edges.clear();trans.clear();
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(bit(j)&g[i]){
            B pair=bit(i)|bit(j),c=g[i]&g[j];
            if(!c)edges.push_back(pair);
            else if(low(c)>j){tri.push_back(pair|c);inside|=pair|c;}
        }
        assert(edges.size()<32);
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
};
Graph graph;
// Weight-one rays form a bipartite graph. Every other ray is
// perpendicular to at most two of them.
bool cone(B S){
    for(auto adj:graph.g)if(popcount(adj&S)>2)return false;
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
            for(B f=z;f;f&=f-1)v|=graph.g[low(f)]&S;
            z=v;
            colour=colour==&a?&b:&a;
        }
    }
    return true;
}
// Propagate weights in every triple and marked pair. A weight
// cannot vanish. Zero in this array denotes an unknown weight.
int w[n];
bool weights(B S,B marked){
    fill(w,w+n,0);
    for(B f=S;f;f&=f-1)w[low(f)]=1;
    vector<B>blocks=graph.tri;
    for(B f=marked;f;f&=f-1)blocks.push_back(graph.edges[low(f)]);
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
struct Mark{
    // Edges marked X,Y,h followed by singleton vertices and
    // vertices perpendicular to h.
    B x,y,h,s,hn;
};

long long graphs,marks,poses,allocations,maps,passed,survivors;
long long before[n+1],after[n+1];
// Groups of F contacts at the occupied Y-leaves. One bit per
// independent choice on F in each of the zero and one lists.
struct Groups{
    Mark m;
    B choices[128];
    int nc;
    B atoms[n],group[n]{},blocked[n]{};
    int natoms,L;
    List zero[n],one[n],all;
    // special is the occupied leaf paired to h, if any.
    B special=0,opp[n]{};
    // After dropping leaves, Y1 and Y0 track feasibility for
    // Y=1 and Y=0, with one bit per deletion.
    bool deletion()const{
        auto& d=del[L];
        Word ok=0;
        for(int u=0;u<nc;u++){
            Word Y1=d.every, Y0=d.every;
            List bitu=List(1)<<u;
            B z0=0,z1=0;
            for(int i=0;i<L;i++){
                if(zero[i]&bitu)z0|=bit(i);
                else Y1&=d.dropLeaf[i];
                if(one[i]&bitu)z1|=bit(i);
                else if(!(z0&bit(i))||(bit(i)&special))Y0&=d.dropLeaf[i];
            }
            for(int i=0;i<L;i++)if(opp[i]&&low(opp[i])>i){
                B j=opp[i];
                if(!((z0&bit(i))&&(z1&j))&&!((z1&bit(i))&&(z0&j)))
                    Y0&=d.dropLeaf[i]|d.dropLeaf[low(j)];
            }
            ok|=Y1|Y0;
            if(ok==d.every)return true;
        }
        return false;
    }
    // Add formal X-leaves as needed and the two centres.
    // Different formal leaves may represent the same ray.
    bool geometry()const{
        B adj[31]{};
        int k=n+L;
        for(int i=0;i<n;i++)adj[i]=graph.g[i];
        auto link=[&](int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);};
        B xs=0;
        for(B f=m.x;f;f&=f-1){
            for(B a=graph.edges[low(f)];a;a&=a-1)link(k,low(a));
            xs|=bit(k++);
        }
        for(int j=0;j<L;j++){
            for(B a=group[j];a;a&=a-1)link(n+j,low(a));
            if(opp[j])link(n+j,n+low(opp[j]));
            if(group[j]&m.s){link(k,n+j);link(k,low(group[j]&m.s));xs|=bit(k++);}
        }
        int H=k++,X=k++,Y=k++;
        assert(k<=31);
        for(B f=xs;f;f&=f-1)link(low(f),X);
        for(int j=0;j<L;j++)link(n+j,Y);
        link(H,X);link(H,Y);
        if(special)link(H,n+low(special));
        for(B f=m.hn;f;f&=f-1)link(H,low(f));
        static cosine::Test ct;
        return !ct.refuted(k,adj,1);
    }
    // Match any subset of the available occupied leaves in
    // pairs. ok tracks choices still feasible with Y=0.
    void match(B t,List ok){
        if(!t){
            if(ok)return;
            ++maps;++before[L];
            if(!deletion())return;
            ++passed;++after[L];
            if(geometry())++survivors;
            return;
        }
        int j=low(t);t^=bit(j);
        match(t,ok&(one[j]|zero[j]));
        for(B f=t;f;f&=f-1){
            int k=low(f);
            if(blocked[j]&group[k])continue;
            opp[j]=bit(k);opp[k]=bit(j);
            match(t^bit(k),ok&((one[j]&zero[k])|(one[k]&zero[j])));
            opp[j]=opp[k]=0;
        }
    }
    // Compute allowed values of each leaf under each choice.
    void placement(){
        ++allocations;
        B eligible=bit(L)-1;
        for(int i=0;i<L;i++){
            B c=group[i],sing=m.s&c;
            int hits=0;B paired=0;
            for(B d=m.y;d;d&=d-1){
                B e=graph.edges[low(d)];
                if(c&e){++hits;paired|=e;}
            }
            if(sing)eligible&=~bit(i);
            one[i]=zero[i]=0;
            for(int j=0;j<nc;j++){
                if(!(c&choices[j]))one[i]|=List(1)<<j;
                if((choices[j]&sing)==sing&&popcount(choices[j]&paired)==hits)
                    zero[i]|=List(1)<<j;
            }
        }
        B t=bit(L)-1;
        special=0;
        match(t,all);
        for(B f=eligible;f;f&=f-1){
            int i=low(f);
            special=bit(i);
            match(t^bit(i),one[i]);
        }
    }
    // Marked Y pairs stay together. Introduce nonempty groups
    // in order of first use. Different units at one leaf have
    // no edge or common neighbour between them.
    void partition(int at,int k){
        if(k+natoms-at<minL)return;
        if(at==natoms){L=k;placement();return;}
        B c=atoms[at],nb=0;
        for(B f=c;f;f&=f-1)nb|=graph.g[low(f)];
        for(int i=0;i<=k;i++){
            B a=group[i];
            if((a&m.s)&&(c&m.s))continue;
            if((blocked[i]&nb)||(a&nb))continue;
            group[i]|=c;blocked[i]|=nb;
            partition(at+1,k+(i==k));
            group[i]=a;blocked[i]&=~nb;
        }
    }
    void prepare(Mark a){
        m=a;
        natoms=nc=0;B used=m.hn;
        for(B f=m.y;f;f&=f-1){
            B v=graph.edges[low(f)];used|=v;atoms[natoms++]=v;
        }
        for(B f=F&~used;f;f&=f-1)atoms[natoms++]=bit(low(f));
        for(B u:graph.trans)if(graph.meets(u,m.x|m.h)){
            assert(nc<63);choices[nc++]=u;
        }
        assert(nc<64);
        if(!nc)return;
        all=(List(1)<<nc)-1;
        partition(0,0);
    }
};
// Every vertex outside a triangle needs a mark or a singleton.
// Check the choice X=Y=1, which cannot work. Enumerate contacts
// at h, including all vertices on a marked h edge.
void emit(B x,B y,B h,B ux,B uy){
    int t=graph.tri.size();
    int p=popcount(x),q=popcount(y);
    int m=max(p,q);
    if(t+min(p,q)<3||m+2*bool(h)>n-minL)return;
    B can=F&~(ux|uy),opt=can&graph.inside,need=can&~graph.inside;
    if(!graph.dag(x|h)||!graph.dag(y|h))return;
    vector<B>good;
    for(B u:graph.trans)if(graph.meets(u,x|y|h))good.push_back(u);
    for(B w=opt;;w=(w-1)&opt){
        B s=w|need;
        bool sat=false;
        for(B u:good)if((s&u)==s){sat=true;break;}
        if(!sat&&weights(s,x|y|h)){
            ++marks;
            B free=F&~(s|ux|uy);
            if(h)free=0;
            for(B f=free;;f=(f-1)&free){
                B hn=h?graph.edges[low(h)]:f;
                bool ok=true;
                for(B k=hn;k;k&=k-1){
                    int j=low(k);
                    if(popcount(graph.g[j])<2)ok=false;
                    if(!h&&(graph.g[j]&hn))ok=false;
                }
                if(m+popcount(hn)<=n-minL&&ok){
                    ++poses;
                    Groups Y;
                    Y.prepare({x,y,h,s,hn});
                }
                if(!f)break;
            }
        }
        if(!w)break;
    }
}
// By symmetry the first of the X and Y marks may be X.
void solve(int i,B x,B y,B h,B ux,B uy){
    if(i<int(graph.edges.size())){
        solve(i+1,x,y,h,ux,uy);
        B z=graph.edges[i];
        if(!(ux&z))solve(i+1,x|bit(i),y,h,ux|z,uy);
        if(!(uy&z)&&x)solve(i+1,x,y|bit(i),h,ux,uy|z);
        if(!h&&!((ux|uy)&z))solve(i+1,x,y,bit(i),ux|z,uy|z);
        return;
    }
    emit(x,y,h,ux,uy);
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    for(int L=minL;L<=n;L++)del[L].init(L);
    while(cin>>graph.g[0]){
        ++graphs;for(int i=1;i<n;i++)cin>>graph.g[i];assert(cin);
        graph.prepare();
        solve(0,0,0,0,0,0);
    }
    assert(cin.eof()&&graphs==(n==8?234:879));
    cerr<<"n "<<n<<" graphs "<<graphs<<" markings "<<marks
        <<" h choices "<<poses<<" partitions "<<allocations
        <<" matchings "<<maps<<" intervals "<<passed
        <<" unresolved "<<survivors<<"\n";
    for(int j=minL;j<=n;j++)
        cerr<<"L "<<j<<" matchings "<<before[j]<<" intervals "<<after[j]<<"\n";
    return survivors?2:0;
}
