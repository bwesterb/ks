// 057zs. A smallest contradiction among the rays active at X.
// Within it, Y is present and NUM other rays are nonorthogonal to Y.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;
using B=uint32_t;
using List=__uint128_t;

static_assert(NUM==9||NUM==10);
constexpr int n=NUM;
constexpr int minL=17-n;
constexpr B bit(int i){return B(1)<<i;}
int low(B f){return countr_zero(f);}
constexpr B F=bit(n)-1;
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
// x and y are masks of edges in the graph on the n old members
// of F. s lists singleton vertices. required lists single vertices
// that must occur in a leaf group.
struct Mark{
    B x,y,s,required;
};
long long graphs,marks,poses,allocations,maps,passed,survivors;
long long thin[n+1],before[n+1],after[n+1],last[n+1],step[n+1];
// Vertices of F are followed by L nonempty groups of neighbours
// of Y and finally Y itself. List has one bit per choice on F.
struct Groups{
    Mark m;
    B choices[128];
    int nc;
    B atoms[n],group[n]{},blocked[n]{};
    int natoms,L;
    List zero[n],one[n],all;
    B special=0,opp[n]{},must,touch;
    B possible1;
    B extraFF=0,required_units=0;
    List alone[n]{};
    // Every extra edge between F and a leaf is necessary. A
    // witness after dropping it selects both ends, hence Y=0,
    // the opposite leaf zero and no other neighbour in the group.
    bool thin_cross()const{
        for(int i=0;i<L;i++)if(group[i]&~required_units){
            List witness=all;
            B skip=bit(i)|opp[i];
            for(int j=0;j<L;j++)if(!(skip&bit(j))){
                if(opp[j]){
                    int k=low(opp[j]);
                    if(j<k)witness&=(one[j]&zero[k])|(one[k]&zero[j]);
                }else witness&=one[j]|((special&bit(j))?0:zero[j]);
            }
            if(opp[i])witness&=zero[low(opp[i])];
            for(B f=group[i]&~required_units;f;f&=f-1)
                if(!(witness&alone[low(f)]))return false;
        }
        return true;
    }
    // At Y=0, each condition on two matched leaves has support
    // on exactly those two leaves. Omit for either deletion, but
    // the other leaf must still allow some value.
    bool deletion()const{
        B left=(bit(L)-1)&~possible1;
        if(!left)return true;
        List per[n],pre[n],post[n];
        for(int i=0;i<L;i++){
            if(opp[i]){
                int j=low(opp[i]);
                per[i]=j>i?((zero[i]&one[j])|(one[i]&zero[j])):all;
            }else per[i]=one[i]|((special&bit(i))?0:zero[i]);
        }
        List up=all,down=all;
        for(int i=0;i<L;i++){
            pre[i]=up;up&=per[i];
            post[L-i-1]=down;down&=per[L-i-1];
        }
        for(B f=left;f;f&=f-1){
            int i=low(f),j=opp[i]?min(i,low(opp[i])):i;
            List ok=pre[j]&post[j];
            if(opp[i])ok&=zero[low(opp[i])]|one[low(opp[i])];
            if(!ok)return false;
        }
        return true;
    }
    struct Active{
        B adj[31]{},home[31]{},contexts[31]{};
        int M=0;
        void link(int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);}
        void add(B p){
            assert(M<31);
            contexts[M]=p;
            for(B f=p;f;f&=f-1)home[low(f)]|=bit(M);
            M++;
        }
        bool possible(B left,B no)const{
            if(!left)return true;
            B choices=0;int best=4;
            for(B f=left;f;f&=f-1){
                B v=contexts[low(f)]&~no;
                int k=popcount(v);
                if(!k)return false;
                if(k<best){best=k;choices=v;}
            }
            for(B f=choices;f;f&=f-1){
                int j=low(f);
                if(possible(left&~home[j],no|adj[j]))return true;
            }
            return false;
        }
    };
    // Check minimality under deleting a vertex of F, Y or an
    // extra edge in F. Submit the remaining graph with the
    // formal normals to the first squared-cosine test.
    void geometry(){
        Active a;int Y=n+L;
        for(int i=0;i<n;i++)a.adj[i]=graph.g[i];
        for(auto t:graph.tri)a.add(t);
        for(B f=m.x;f;f&=f-1)a.add(graph.edges[low(f)]);
        for(int j=0;j<L;j++){
            a.link(n+j,Y);
            for(B q=group[j];q;q&=q-1)a.link(n+j,low(q));
            if(opp[j]&&j<low(opp[j])){
                int k=low(opp[j]);a.link(n+j,n+k);
                a.add(bit(Y)|bit(n+j)|bit(n+k));
            }
            if(special&bit(j))a.add(bit(Y)|bit(n+j));
            if(group[j]&m.s)a.add((group[j]&m.s)|bit(n+j));
            for(B q=m.y;q;q&=q-1)if(group[j]&graph.edges[low(q)])
                a.add(graph.edges[low(q)]|bit(n+j));
        }
        B req=bit(a.M)-1;
        if(!a.home[Y]||!a.possible(req&~a.home[Y],0))return;
        for(int i=0;i<n;i++)if(!a.possible(req&~a.home[i],0))return;
        ++thin[L];
        for(B f=extraFF;f;f&=f-1){
            B e=graph.edges[low(f)];int u=low(e),v=low(e&(e-1));
            if(!a.possible(req&~(a.home[u]|a.home[v]),a.adj[u]|a.adj[v]))return;
        }
        ++passed;++after[L];
        int k=Y+1;
        B hs=0;
        for(int i=0;i<a.M;i++)if(popcount(a.contexts[i])==2){
            for(B f=a.contexts[i];f;f&=f-1)a.link(k,low(f));
            hs|=bit(k++);
        }
        int X=k++;assert(k<=31);
        for(B f=hs;f;f&=f-1)a.link(X,low(f));
        static cosine::Test ct;
        if(ct.refuted(k,a.adj,1))return;
        ++survivors;++last[L];
        cout<<Y<<" "<<k;for(int i=0;i<k;i++)cout<<" "<<a.adj[i];cout<<"\n";
    }
    // Try all matchings. ok tracks the choices on F that have
    // not yet been obstructed when Y=0. Special denotes the
    // possible leaf in a pair context with Y.
    void match(B t,List ok){
        if(!t){
            if(ok)return;
            ++maps;++before[L];
            if(!deletion())return;
            ++step[L];
            if(!thin_cross())return;
            geometry();
            return;
        }
        int j=low(t);t^=bit(j);
        if(touch&bit(j))match(t,ok&(one[j]|zero[j]));
        for(B f=t;f;f&=f-1){
            int k=low(f);
            if(blocked[j]&group[k])continue;
            opp[j]=bit(k);opp[k]=bit(j);
            match(t^bit(k),ok&((one[j]&zero[k])|(one[k]&zero[j])));
            opp[j]=opp[k]=0;
        }
    }
    // one and zero record the allowed values of each leaf.
    // alone tests which extra contacts could be necessary.
    // possible1 marks leaves whose deletion permits Y=1.
    void placement(){
        ++allocations;
        B eligible=bit(L)-1;
        touch=0;
        for(int i=0;i<L;i++){
            B c=group[i],sing=m.s&c;
            int hits=0;B paired=0;
            for(B d=m.y;d;d&=d-1){
                B e=graph.edges[low(d)];
                if(c&e){++hits;paired|=e;}
            }
            if(sing)eligible&=~bit(i);
            if(sing|paired)touch|=bit(i);
            one[i]=zero[i]=0;
            for(B f=c&~required_units;f;f&=f-1){
                int u=low(f);alone[u]=0;
                for(int j=0;j<nc;j++)if((choices[j]&c)==bit(u))alone[u]|=List(1)<<j;
                if(!alone[u])return;
            }
            for(int j=0;j<nc;j++){
                if(!(c&choices[j]))one[i]|=List(1)<<j;
                if((choices[j]&sing)==sing&&popcount(choices[j]&paired)==hits)
                    zero[i]|=List(1)<<j;
            }
        }
        possible1=0;
        for(int i=0;i<L;i++)if(touch&bit(i)){
            List up=all;
            for(int j=0;j<L;j++)if(j!=i)up&=zero[j];
            if(up)possible1|=bit(i);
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
    // Y marks stay together as units. Other vertices are
    // individual units and can have no leaf when allowed by
    // their active degree and contexts.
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
        if(!(c&must)&&popcount(c)==1)partition(at+1,k);
    }
    void prepare(Mark a){
        m=a;
        extraFF=(bit(graph.edges.size())-1)&~(m.x|m.y);
        required_units=m.s;
        for(B f=m.y;f;f&=f-1)required_units|=graph.edges[low(f)];
        natoms=nc=0;B used=0;
        for(B f=m.y;f;f&=f-1){
            B v=graph.edges[low(f)];used|=v;atoms[natoms++]=v;
        }
        for(B f=F&~used;f;f&=f-1)atoms[natoms++]=bit(low(f));
        for(B u:graph.trans)if(graph.meets(u,m.x)){
            assert(nc<120);choices[nc++]=u;
        }
        assert(nc<128);
        if(!nc)return;
        all=(List(1)<<nc)-1;
        must=m.required;partition(0,0);
    }
};
// Use one marking per orbit of the automorphism group of F.
struct Sym{
    B image[32],vertex[n];
    B map(B a,const B* f){
        B y=0;
        for(B t=a;t;t&=t-1)y|=f[low(t)];
        return y;
    }
};
vector<Sym> sym;
int perm[n]{};
void extend(int i,B left,bool id){
    if(i==n){
        if(id)return;
        Sym a{};
        for(int j=0;j<n;j++)a.vertex[j]=bit(perm[j]);
        int k=0;
        for(B p:graph.edges){
            B q=a.map(p,a.vertex);
            auto it=find(graph.edges.begin(),graph.edges.end(),q);
            assert(it!=graph.edges.end());
            a.image[k++]=bit(it-graph.edges.begin());
        }
        sym.push_back(a);return;
    }
    for(B f=left;f;f&=f-1){
        int j=low(f);
        if(popcount(graph.g[i])!=popcount(graph.g[j]))continue;
        bool ok=true;
        for(int k=0;k<i;k++)if(bool(graph.g[i]&bit(k))!=bool(graph.g[j]&bit(perm[k]))){ok=false;break;}
        if(!ok)continue;
        perm[i]=j;
        extend(i+1,left^bit(j),id&&i==j);
    }
}
bool minimal(B x,B y,B s){
    for(auto& a:sym){
        B X=a.map(x,a.image);
        if(X<x)return false;
        if(X>x)continue;
        B Y=a.map(y,a.image);
        if(Y<y)return false;
        if(Y>y)continue;
        if(a.map(s,a.vertex)<s)return false;
    }
    return true;
}
B one,two;
// Enumerate singleton sets and reject markings that allow
// Y=1. one,two are degree classes inside F.
void emit(B x,B y,B ux,B uy){
    int t=graph.tri.size();
    int p=popcount(x),q=popcount(y);
    if((n==10&&t+p<3)||p>3||q>n-minL)return;
    if(uy&one)return;
    B can=F&~(ux|uy),opt=can&graph.inside,need=can&~graph.inside;
    if(!graph.dag(x)||!graph.dag(y))return;
    vector<B>good;
    for(B u:graph.trans)if(graph.meets(u,x|y))good.push_back(u);
    for(B w=opt;;w=(w-1)&opt){
        B s=w|need;
        bool sat=popcount(s)+max(p,q)>7;
        for(B u:good)if((s&u)==s){sat=true;break;}
        if(!sat&&weights(s,x|y)){
            ++marks;
            if(minimal(x,y,s)){
                ++poses;
                B req=s|one|(two&graph.inside);
                Groups Y;
                Y.prepare({x,y,s,req});
            }
        }
        if(!w)break;
    }
}
void solve(int i,B x,B y,B ux,B uy){
    if(i<int(graph.edges.size())){
        solve(i+1,x,y,ux,uy);
        B z=graph.edges[i];
        if(!(ux&z)&&popcount(x)<3)solve(i+1,x|bit(i),y,ux|z,uy);
        if(!(uy&z)&&popcount(y)<n-minL)solve(i+1,x,y|bit(i),ux,uy|z);
        return;
    }
    emit(x,y,ux,uy);
}
void report(){
    cerr<<"n "<<n<<" graphs "<<graphs<<" markings "<<marks
        <<" canonical "<<poses<<" partitions "<<allocations<<" matchings "<<maps
        <<" intervals "<<passed<<" for next test "<<survivors<<"\n";
    for(int j=minL;j<=n;j++)
        cerr<<"L "<<j<<" matchings "<<before[j]<<" leaf "<<step[j]<<" thin "<<thin[j]<<" intervals "<<after[j]<<" survivors "<<last[j]<<"\n";
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    while(cin>>graph.g[0]){
        ++graphs;for(int i=1;i<n;i++)cin>>graph.g[i];assert(cin);
        graph.prepare();sym.clear();extend(0,F,true);
        one=two=0;
        for(int i=0;i<n;i++){
            int d=popcount(graph.g[i]);
            if(d==1)one|=bit(i);
            if(d==2)two|=bit(i);
        }
        solve(0,0,0,0,0);
        if(graphs%250==0)report();
    }
    assert(cin.eof()&&graphs==(n==9?879:3839));
    report();
}
