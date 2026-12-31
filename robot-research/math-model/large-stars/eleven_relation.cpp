// 057zv. A smallest contradiction among the rays active at X.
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


#ifndef NUM
#define NUM 11
#endif
constexpr int n=NUM;
static_assert(n==9||n==10||n==11);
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
// F choices covering the triples, and candidates restoring a
// vertex deletion or an extra edge deletion in the F graph.
struct Trial{
    B choice,hit;
};
Trial valid[1<<n],drop[n][1<<n],need[31][1<<n];
int nv,nd[n],ne[31];
B unavoidable;
void matrix(){
    nv=0;fill(nd,nd+n,0);fill(ne,ne+31,0);
    for(B p=0;p<=F;p++){
        B missed=F;bool ok=true;
        for(B b:graph.tri){
            if(popcount(p&b)>1){ok=false;break;}
            if(!(p&b))missed&=b;
        }
        if(!ok||!missed)continue;
        B hit=0,bad=0;
        for(int i=0;i<int(graph.edges.size());i++){
            B b=graph.edges[i];
            if(p&b)hit|=bit(i);
            if((p&b)==b)bad|=bit(i);
        }
        if(bad){
            if(missed==F&&popcount(bad)==1){
                int j=low(bad);need[j][ne[j]++]={p,hit};
            }
        }else{
            if(missed==F)valid[nv++]={p,hit};
            for(B f=missed&~p;f;f&=f-1){
                int j=low(f);drop[j][nd[j]++]={p,hit};
            }
        }
    }
    unavoidable=0;
    for(int j=0;j<int(graph.edges.size());j++)if(!ne[j])unavoidable|=bit(j);
}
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
// Partition into equal and opposite classes, with the current
// number of possible occupied labels and true or excluded literals.
struct Holder{
    static constexpr int N=n+1;
    B eq[N],ne[N];
    List yes=0,no=0;
    int count;
};
constexpr int S0=n*(n+1)/2;
constexpr int E0=n*n;
constexpr List lb(int i){return List(1)<<i;}
int lidx(List v){
    if(B(v))return countr_zero(B(v));
    if((uint64_t)v)return countr_zero((uint64_t)v);
    return 64+countr_zero((uint64_t)(v>>64));
}
int size128(List v){return popcount((uint64_t)v)+popcount((uint64_t)(v>>64));}
int leftidx[E0],rightidx[E0];
int ind(int i,int j){if(j<i)swap(i,j);return j*(j-1)/2+i;}
List incident[n+1]{};long long calls,initials,nodes,cover,finals,bare,fig[12];
void stats(){cerr<<"runs "<<calls<<" initial "<<initials<<" nodes "<<nodes<<" cover "<<cover<<" finals "<<finals<<" bare "<<bare;
    for(int j=minL;j<=n;j++)cerr<<" "<<j<<":"<<fig[j];
    cerr<<"\n";
}
// Linear sign equations for oriented active projections.
// Bit 0 indexes the constant term. Other bits index variables.
struct Binary{
    using V=__uint128_t;
    struct Line{
        V lo=0,hi=0;
        void add(int i){
            assert(i>=0&&i<256);
            if(i<128)lo^=V(1)<<i;
            else hi^=V(1)<<(i-128);
        }
        bool check()const{return hi||lo>1;}
        int first()const{return lo?lidx(lo):128+lidx(hi);}
        Line operator^(Line p)const{return {lo^p.lo,hi^p.hi};}
    };
    Line lin[256]{},seen[256]{};
    bool add(Line t){
        while(t.check()){
            int u=t.first();
            if(!u){
                Line q=t;
                q.lo^=1;
                u=q.first();
            }
            if(!lin[u].check()){lin[u]=t;return true;}
            t=t^lin[u];
        }
        return !t.lo;
    }
    bool check(int k,B *adj,B *mate,B *maybe){
        int representative[32]{};
        bool neg[32]{};
        int r=0;
        auto id=[](int i,int j){if(j<i)swap(i,j);return j*(j-1)/2+i+1;};
        for(int i=0;i<k;i++){
            int u=mate[i]?low(mate[i]):i;
            if(u<i){representative[i]=representative[u];neg[i]=true;}
            else representative[i]=r++;
        }
        auto dir=[&](int i,int j){
            int a=representative[i],b=representative[j];assert(a!=b);
            Line t;t.add(id(a,b));
            if(neg[i]^neg[j]^(b<a))t.add(0);
            return t;
        };
        for(int i=0;i<k;i++)for(B f=adj[i]&~(bit(i+1)-1);f;f&=f-1){
            int j=low(f);
            if(adj[i]&adj[j]){
                int t=low(adj[i]&adj[j]);
                if(t>j){
                    if(!add(dir(i,j)^dir(j,t))||!add(dir(i,j)^dir(t,i)))return false;
                }
            }
            for(B a=adj[i]^bit(j);a;a&=a-1){
                int u=low(a);
                for(B b=adj[j]^bit(i);b;b&=b-1){
                    int v=low(b);
                    if(u==v||maybe[u]&bit(j)||maybe[v]&bit(i))continue;
                    Line t=dir(u,j)^dir(i,v);
                    int z=id(u,v);
                    if((mate[u]&adj[v])||(mate[v]&adj[u])){
                        if(!add(t))return false;
                    }else if(seen[z].check()){
                        if(!add(t^seen[z]))return false;
                    }else seen[z]=t;
                }
            }
        }
        return true;
    }
};
// Search for leaf conflicts blocking every independent choice.
struct Relation{
    B x,y,s;
    int K;
    static constexpr int special=n;
    B pieces[n],unit[n]{};
    B roles;
    vector<List> req;
    static List equalities(B v){
        List all=0;
        for(B t=v;t;t&=t-1)for(B u=t&(t-1);u;u&=u-1)all|=lb(ind(low(t),low(u)));
        return all;
    }
    static List across(B v,B w,int offset){
        List all=0;
        for(B t=v;t;t&=t-1)for(B u=w;u;u&=u-1)all|=lb(offset+ind(low(t),low(u)));
        return all;
    }
    // Join parity components. The Y-leaf B cannot have an opposite.
    bool merge(Holder& d,int p){
        int i=leftidx[p],j=rightidx[p];
        bool ne=p>=S0;
        B a=d.eq[i],b=d.ne[i],c=ne?d.ne[j]:d.eq[j],e=ne?d.eq[j]:d.ne[j];
        if((a|b)&(c|e))return false;
        int cost=(bool(a&F)&&bool(c&F))+(bool(b&F)&&bool(e&F));
        if((d.count-=cost)<minL)return false;
        B L=a|c,R=b|e;
        if(((L|R)&bit(n))&&L&&R)return false;
        List links=equalities(L)|equalities(R)|across(L,R,S0);
        if(links&d.no)return false;
        d.yes|=links;
        for(B t=L;t;t&=t-1){int k=low(t);d.eq[k]=L;d.ne[k]=R;}
        for(B t=R;t;t&=t-1){int k=low(t);d.eq[k]=R;d.ne[k]=L;}
        List other=across(L,R,0);
        d.no|=other;
        d.no|=(equalities(L&F)|equalities(R&F))<<S0;
        return true;
    }
    struct Case{
        B guard;
        int from,to;
    };
    Case witness[64];
    int nw=0,nr=0;
    List rows[1<<(n+5)];
    B mandatory,initial;
    // A witness for a dropped edge or vertex must avoid every
    // still-imposed conflict. Return true for a witness choosing Y.
    bool append(Trial e,B omit=0,B edge=0){
        B u=e.choice;
        B z=0;
        for(B f=u&~edge;f;f&=f-1)z|=unit[low(f)];
        B o=roles&~z;
        if(omit)o&=~unit[low(omit)];
        if(!o&&!edge)return true;
        List row=across(z,o|bit(special),0)|((equalities(z)|equalities(o))<<S0);
        assert(nr<int(size(rows)));
        rows[nr++]=row;
        return false;
    }
    bool save(int j,B guard=0){
        if(nr==j&&!guard)return false;
        assert(nw<int(size(witness)));
        witness[nw++]={guard,j,nr};
        return true;
    }
    bool checks(const Holder& d,B active){
        for(int i=0;i<nw;i++){
            auto [g,a,b]=witness[i];
            if(g&&!(g&active))continue;
            while(a<b&&(rows[a]&d.yes))a++;
            if(a==b)return false;
        }
        return true;
    }
    List original[1<<n];
    B misses[1<<n];
    int no;
    // Try to restore a selection after deleting the complete leaf q.
    bool erase(const Holder& d,B q){
        List sub=d.yes;
        for(B f=q;f;f&=f-1)sub&=~incident[low(f)];
        for(int i=0;i<no;i++)if(!(misses[i]&~q)||!(original[i]&sub))return true;
        return false;
    }
    // Build the projected graph with one vertex per current group.
    // Maybe-coincident leaf labels are exempted from strict tests.
    bool dag_filter(const Holder& d,B reps){
        B adj[32]{},active[32]{},dirs[32]{};
        int L=popcount(reps),Y=n+L;
        auto link=[&](int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);};
        auto pair=[&](int i,int j){active[i]=bit(j);active[j]=bit(i);};
        for(int i=0;i<n;i++)adj[i]=graph.g[i];
        int index[n]{},at=n;
        for(B f=reps;f;f&=f-1)index[low(f)]=at++;
        for(B f=reps;f;f&=f-1){
            int i=low(f),a=index[i];
            link(a,Y);
            if(d.ne[i])link(a,index[low(d.ne[i])]);
            if(d.eq[i]&bit(special))pair(a,Y);
            for(B t=d.eq[i]&F;t;t&=t-1)
                for(B u=pieces[low(t)];u;u&=u-1){
                    int j=low(u);link(j,a);
                    if(s&bit(j))pair(j,a);
                }
        }
        for(B f=x;f;f&=f-1){
            B v=graph.edges[low(f)];
            pair(low(v),low(v&(v-1)));
        }
        B maybe[32]{};
        if(L>minL)
            for(B f=reps;f;f&=f-1)
                for(B g=f&(f-1);g;g&=g-1)
                    if(!(d.no&lb(ind(low(f),low(g))))){
                        int i=index[low(f)],j=index[low(g)];
                        maybe[i]|=bit(j);maybe[j]|=bit(i);
                    }
        for(int i=0;i<=Y;i++)if(active[i]){
            int j=low(active[i]);
            dirs[i]=adj[j]&~(bit(i)|maybe[i]);
        }
        B live=bit(Y+1)-1;
        while(live){
            B ready=0;
            for(B f=live;f;f&=f-1)if(!(dirs[low(f)]&live))ready|=bit(low(f));
            if(!ready)return false;
            live&=~ready;
        }
        Binary test;
        return test.check(Y+1,adj,active,maybe);
    }
    // All selection rows blocked. Repeated leaf labels may still
    // correspond to a single actual leaf. Force a merge when needed.
    void final(const Holder& d){
        ++cover;
        B contacts=roles;
        for(int i=0;i<K;i++)if(d.ne[i]||popcount(d.eq[i])>1)contacts|=bit(i);
        B reps=0;
        for(B u=contacts;u;u&=u-1)reps|=bit(low(d.eq[low(u)]));
        int L=popcount(reps);
        if(L<minL)return;
        if(mandatory&~contacts)return;
        if(!checks(d,contacts))return;
        for(B f=reps;f;f&=f-1){
            int i=low(f);
            if(erase(d,d.eq[i]&F))continue;
            if(L==minL)return;
            Holder free=d;
            for(B g=reps&~bit(i);g;g&=g-1){
                int p=ind(i,low(g));
                Holder branch=free;
                if(merge(branch,p))final(branch);
                free.no|=lb(p);
            }
            return;
        }
        ++finals;
        if(!dag_filter(d,reps))return;
        ++fig[L];
        using M=cosine::Mask;
        M adj[cosine::Max]{};
        int Y=n+L,k=Y+1;
        static_assert(cosine::Max>=2*n+2+8+1);
        auto link=[&](int i,int j){adj[i]|=M(1)<<j;adj[j]|=M(1)<<i;};
        for(int i=0;i<n;i++)adj[i]=graph.g[i];
        M hs=0;int index[n]{},at=n;
        for(B f=reps;f;f&=f-1)index[low(f)]=at++;
        for(B f=reps;f;f&=f-1){
            int i=low(f),a=index[i];
            link(a,Y);
            if(d.ne[i])link(a,index[low(d.ne[i])]);
            if(d.eq[i]&bit(special)){
                link(a,k);link(Y,k);hs|=M(1)<<k++;
            }
            for(B t=d.eq[i]&F;t;t&=t-1)
                for(B u=pieces[low(t)];u;u&=u-1){
                    int j=low(u);link(j,a);
                    if(s&bit(j)){link(j,k);link(a,k);hs|=M(1)<<k++;}
                }
        }
        for(B f=x;f;f&=f-1){
            for(B u=graph.edges[low(f)];u;u&=u-1)link(k,low(u));
            hs|=M(1)<<k++;
        }
        int X=k++;assert(k<=cosine::Max);
        for(M f=hs;f;f&=f-1)link(countr_zero(f),X);
        static cosine::Test ct;
        if(ct.refuted(k,adj,1))return;
        ++bare;
        cout<<Y<<" "<<k;
        for(int i=0;i<k;i++)cout<<" "<<adj[i];
        cout<<"\n";
        return;
    }
    // Branch on the first true literal in a shortest remaining row.
    void search(Holder d){
        ++nodes;
        int least=1000;
        List branch=0;
        for(List row:req)if(!(row&d.yes)){
            List can=row&~d.no;
            int k=size128(can);
            if(!k)return;
            if(k<least){least=k;branch=can;}
        }
        if(!branch)return final(d);
        B contacts=roles;
        for(int i=0;i<K;i++)if(d.ne[i]||popcount(d.eq[i])>1)contacts|=bit(i);
        if(!checks(d,contacts))return;
        for(List q=branch;q;q&=q-1){
            int p=lidx(q);
            Holder now=d;
            if(merge(now,p))search(now);
            d.no|=lb(p);
        }
        return;
    }
    // Units are Y pairs followed by individual unmarked vertices.
    void run(B X,B Y,B S,B forced){
        ++calls;
        x=X;y=Y;s=S;
        K=0;roles=0;req.clear();
        B used=0;
        auto put=[&](B c,bool role){
            for(B f=c;f;f&=f-1)unit[low(f)]=bit(K);
            pieces[K]=c;
            if(role)roles|=bit(K);
            ++K;
        };
        for(B f=y;f;f&=f-1){
            B v=graph.edges[low(f)];used|=v;
            put(v,true);
        }
        for(B f=F&~used;f;f&=f-1)put(bit(low(f)),s&bit(low(f)));
        mandatory=roles;
        for(B f=forced;f;f&=f-1)mandatory|=unit[low(f)];
        Holder d;
        d.count=K;
        B adj[n]{};
        for(int i=0;i<K;i++){
            B c=pieces[i];
            d.eq[i]=bit(i);d.ne[i]=0;
            for(B f=c;f;f&=f-1)adj[i]|=graph.g[low(f)];
            if(c&s)d.no|=lb(ind(i,special));
            for(int j=0;j<i;j++){
                B v=pieces[j];
                if(adj[i]&v){
                    d.no|=lb(ind(i,j))|lb(ind(i,j)+S0);
                }else if((adj[i]&adj[j])||((c&s)&&(v&s)))d.no|=lb(ind(i,j));
            }
        }
        d.eq[special]=bit(special);d.ne[special]=0;
        nw=nr=no=0;
        for(int i=0;i<nv;i++)if(!(x&~valid[i].hit)){
            B u=valid[i].choice,z=0;
            for(B f=u;f;f&=f-1)z|=unit[low(f)];
            B o=roles&~z;
            if(!o)return;
            List row=across(z,o|bit(special),0)|((equalities(z)|equalities(o))<<S0);
            row&=~d.no;
            if(!row)return;
            original[no]=row;misses[no++]=o;
            bool small=false;
            for(List r:req)if(!(r&~row)){small=true;break;}
            if(!small)req.push_back(row);
            rows[nr++]=across(z,o,0)|(equalities(o)<<S0);
        }
        if(!save(0))return;
        for(B f=(bit(graph.edges.size())-1)&~(x|y);f;f&=f-1){
            int j=low(f),start=nr;
            bool sat=false;
            for(int i=0;i<ne[j];i++)if(!(x&~need[j][i].hit)&&append(need[j][i])){sat=true;break;}
            if(sat)nr=start;
            else if(!save(start))return;
        }
        for(int j=0;j<n;j++){
            int start=nr;B skip=0;
            for(B f=x;f;f&=f-1)if(graph.edges[low(f)]&bit(j))skip|=bit(low(f));
            bool sat=false;
            for(int i=0;i<nd[j];i++)if(!(x&~(drop[j][i].hit|skip))&&append(drop[j][i],bit(j))){sat=true;break;}
            if(sat)nr=start;
            else if(!save(start))return;
        }
        for(B f=(bit(K)-1)&~roles;f;f&=f-1){
            B q=pieces[low(f)];int start=nr;
            for(int i=0;i<nv;i++)if(!(x&~valid[i].hit)&&(valid[i].choice&q))
                append(valid[i],0,q);
            save(start,bit(low(f)));
        }
        ++initials;
        search(d);
    }
};
struct Init{
    Init(){
        for(int i=0;i<n;i++)for(int j=i+1;j<=n;j++){
            leftidx[ind(i,j)]=i;rightidx[ind(i,j)]=j;
            incident[i]|=lb(ind(i,j));incident[j]|=lb(ind(i,j));
            if(j<n){incident[i]|=lb(S0+ind(i,j));incident[j]|=lb(S0+ind(i,j));}
            if(j<n){leftidx[S0+ind(i,j)]=i;rightidx[S0+ind(i,j)]=j;}
        }
    }
} constants;
long long graphs,marks,poses;
bool minimal(B x,B y,B s){
    for(auto& a:sym){
        B X=a.map(x,a.image),Y=a.map(y,a.image);
        if(X<x)return false;
        if(X>x)continue;
        if(Y<y)return false;
        if(Y>y)continue;
        if(a.map(s,a.vertex)<s)return false;
    }
    return true;
}
B one,two;
void emit(B x,B y,B ux,B uy){
    int t=graph.tri.size();
    int p=popcount(x),q=popcount(y);
    if((n==11&&t+p<3)||p>5||q>n-minL||unavoidable&~(x|y))return;
    if(uy&one)return;
    B can=F&~(ux|uy),opt=can&graph.inside,need=can&~graph.inside;
    if(popcount(need)+max(p,q)>8)return;
    if(!graph.dag(x)||!graph.dag(y))return;
    vector<B>good;
    for(B u:graph.trans)if(graph.meets(u,x|y))good.push_back(u);
    for(B w=opt;;w=(w-1)&opt){
        B s=w|need;
        bool sat=popcount(s)+max(p,q)>8;
        for(B u:good)if((s&u)==s){sat=true;break;}
        if(!sat&&weights(s,x|y)){
            ++marks;
            if(minimal(x,y,s)){
                ++poses;
                static Relation z;
                z.run(x,y,s,one|(two&graph.inside));
            }
        }
        if(!w)break;
    }
}
void solve(int i,B x,B y,B ux,B uy){
    if(i<int(graph.edges.size())){
        if(!(unavoidable&bit(i)))solve(i+1,x,y,ux,uy);
        B z=graph.edges[i];
        if(!(ux&z))solve(i+1,x|bit(i),y,ux|z,uy);
        if(!((uy|one)&z))solve(i+1,x,y|bit(i),ux,uy|z);
        return;
    }
    emit(x,y,ux,uy);
}
void report(){
    cerr<<"graphs "<<graphs<<" marks "<<marks<<" canonical "<<poses<<"\n";
    stats();
}
int main(){
    while(cin>>graph.g[0]){
        ++graphs;for(int i=1;i<n;i++)cin>>graph.g[i];assert(cin);
        graph.prepare();sym.clear();extend(0,F,true);matrix();
        one=two=0;
        for(int i=0;i<n;i++){
            if(popcount(graph.g[i])==1)one|=bit(i);
            if(popcount(graph.g[i])==2)two|=bit(i);
        }
        solve(0,0,0,0,0);
        if(graphs%250==0)report();
    }
    report();
}
