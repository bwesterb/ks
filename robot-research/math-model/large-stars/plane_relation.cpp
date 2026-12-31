// 057zza. A smallest contradiction among the rays active at Y
// when X is omitted. The lower-case x marks pairs spanning Y,
// y marks pairs in triples completed by an old X-leaf, and s
// records singleton vertices paired with an old X-leaf.
#include <algorithm>
#ifdef __BMI2__
#include <immintrin.h>
#endif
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
#define NUM 12
#endif
constexpr int n=NUM;
static_assert(n>=9&&n<=12);
constexpr int minL=18-n;
#ifdef KS_OMIT_SECOND
static_assert(n==12);
#define MIN_UNTOUCHED 3
#else
#define MIN_UNTOUCHED 4
#endif
constexpr B bit(int i){return B(1)<<i;}
int low(B f){return countr_zero(f);}
constexpr B F=bit(n)-1;
#include "active_markings.hpp"
long long candidates,covered,vertices,after_leaf,unresolved;
List incident[12]{},eqMask[1<<n]{};
constexpr int S0=n*(n-1)/2;
constexpr int E0=S0+36;
constexpr List lb(int i){return List(1)<<i;}
int lidx(List u){return uint64_t(u)?countr_zero(uint64_t(u)):64+countr_zero(uint64_t(u>>64));}
int size128(List u){return popcount(uint64_t(u))+popcount(uint64_t(u>>64));}
int leftidx[E0],rightidx[E0];
int ind(int i,int j){if(j<i)swap(i,j);return j*(j-1)/2+i;}
struct Init{Init(){
    for(int j=0;j<n;j++)for(int i=0;i<j;i++){
        int p=ind(i,j);incident[i]|=lb(p);incident[j]|=lb(p);leftidx[p]=i;rightidx[p]=j;
        if(j<9){incident[i]|=lb(p+S0);incident[j]|=lb(p+S0);leftidx[p+S0]=i;rightidx[p+S0]=j;}
    }
    for(B a=1;a<=F;a++){
        int i=low(a);B b=a&(a-1);eqMask[a]=eqMask[b];
        for(B f=b;f;f&=f-1)eqMask[a]|=lb(ind(i,low(f)));
    }
}} init;
struct Holder{
    B eq[n],ne[n];
    int count;
    List yes=0,no=0;
};
long long nodes,finals,achieved,actual;
#define KS_EXTERNAL
#include "active_signs.hpp"
struct Label{
    B x,y,s;
    int k,na;
    B pieces[n],unit[n],roles;
    vector<List> req;
    static List equalities(B v){return eqMask[v];}
    static List across(B v,B w,int offset){
        return (eqMask[v|w]^eqMask[v]^eqMask[w])<<offset;
    }
    bool merge(Holder& d,int p){
        int i=leftidx[p],j=rightidx[p];
        bool ne=p>=S0;
        B a=d.eq[i],b=d.ne[i],c=ne?d.ne[j]:d.eq[j],e=ne?d.eq[j]:d.ne[j];
        if((a|b)&(c|e))return false;
        int cost=(bool(a&roles)&&bool(c&roles))+(bool(b&roles)&&bool(e&roles));
        if((d.count-=cost)<minL)return false;
        B L=a|c,R=b|e;
        List links=equalities(L)|equalities(R)|across(L&roles,R&roles,S0);
        if(links&d.no)return false;
        for(B t=L;t;t&=t-1)for(B v=R;v;v&=v-1)
            if(opp[low(t)]&bit(low(v)))return false;
        d.yes|=links;
        for(B t=L;t;t&=t-1){int k=low(t);d.eq[k]=L;d.ne[k]=R;}
        for(B t=R;t;t&=t-1){int k=low(t);d.eq[k]=R;d.ne[k]=L;}
        d.no|=across(L,R,0);
        d.no|=(equalities(L&roles)|equalities(R&roles))<<S0;
        return true;
    }
    B opp[n];
    struct Case{
        B guard;
        int from,to;
    };
    Case witness[64];
    int nw=0,nr=0;
    List rows[1<<(n+5)];
    B mandatory;
    int missing=0;
    B alone;
    // Give each chosen vertex its unit bit. The only possible
    // erasure here is of a single optional contact.
    B obtain(const Trial& e,B erase=0)const{
        B u=e.choice&~erase;
#ifdef __BMI2__
        return _pext_u32(e.hit,y)|(_pext_u32(u,s)<<popcount(y))|(_pext_u32(u,alone)<<na);
#else
        B z=0;
        for(B f=u;f;f&=f-1)z|=unit[low(f)];
        return z;
#endif
    }

    // A witness for a dropped edge or vertex must avoid every
    // still-imposed conflict. A trivial witness can skip the test.
    bool append(Trial e,B omit=0,B edge=0){
        B z=obtain(e,edge);
        B o=roles&~z;
        if(omit)o&=~unit[low(omit)];
        if(!o&&!edge)return true;
        List row=across(z,o,0)|(equalities(o)<<S0);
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
    // At a complete list, all surviving optional contacts are
    // necessary. Test leaf deletions and allow further identifications
    // where required. Then check absolute projections and signs.
    void terminal(Holder& d){
        ++finals;
        B used=roles;
        for(int i=na;i<k;i++)if(popcount(d.eq[i])>1)used|=bit(i);
        if(mandatory&~used)return;
        if(n-popcount(y)-popcount(used)<missing)return;
        if(!checks(d,used))return;
        ++vertices;
        int idx[n]{},at=n;
        B reps=0;
        for(int i=0;i<na;i++){
            int u=low(d.eq[i]);
            if(u==i){idx[i]=at++;reps|=bit(i);}
            else idx[i]=idx[u];
        }
        assert(at==n+d.count);
        for(B f=reps;f;f&=f-1){
            int i=low(f);
            if(erase(d,d.eq[i]))continue;
            if(d.count==minL)return;
            for(B u=reps^bit(i);u;u&=u-1){
                int j=low(u),p=ind(i,j);
                if(d.no&lb(p))continue;
                Holder q=d;
                if(merge(q,p))terminal(q);
                d.no|=lb(p);
            }
            return;
        }
        ++after_leaf;
        B adj[32]{},active[32]{},maybe[32]{},dirs[32]{};
        auto link=[&](int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);};
        auto pair=[&](int i,int j){active[i]=bit(j);active[j]=bit(i);};
        for(int i=0;i<n;i++)adj[i]=graph.g[i];
        for(B f=reps;f;f&=f-1){
            int i=low(f),a=idx[i];
            if(d.ne[i])link(a,idx[low(d.ne[i])]);
            for(B u=d.eq[i];u;u&=u-1)for(B v=pieces[low(u)];v;v&=v-1){
                int j=low(v);link(j,a);
                if(s&bit(j))pair(j,a);
            }
            if(d.count>minL)for(B t=f&(f-1);t;t&=t-1)
                if(!(d.no&lb(ind(i,low(t))))){
                    int b=idx[low(t)];
                    maybe[a]|=bit(b);maybe[b]|=bit(a);
                }
        }
        for(B f=x;f;f&=f-1){
            B v=graph.edges[low(f)];pair(low(v),low(v&(v-1)));
        }
        for(int i=0;i<at;i++)if(active[i])dirs[i]=adj[low(active[i])]&~(bit(i)|maybe[i]);
        B live=bit(at)-1;
        while(live){
            B ready=0;
            for(B f=live;f;f&=f-1)if(!(dirs[low(f)]&live))ready|=bit(low(f));
            if(!ready)return;
            live&=~ready;
        }
        ++achieved;
        Binary test;
        for(int j=n;j<at;j++)link(at,j);
        if(!test.check(at+1,adj,active,maybe))return;
        ++actual;
        using M=cosine::Mask;
        static_assert(cosine::Max>=32);
        M h[cosine::Max]{};
        int size=at+1;
        for(int i=0;i<size;i++)h[i]=adj[i];
        int Y=size++;
        auto edge=[&](int i,int j){h[i]|=M(1)<<j;h[j]|=M(1)<<i;};
        for(int i=0;i<at;i++)if(active[i]&&i<low(active[i])){
            edge(size,i);edge(size,low(active[i]));edge(size,Y);
            ++size;
        }
        static cosine::Test ct;
        if(ct.refuted(size,h,1))return;
        ++unresolved;
        cout<<n<<" "<<at<<" "<<size;for(int i=0;i<size;i++)cout<<" "<<h[i];cout<<"\n";
    }
    // Branch on the first statement taken in a short unmet row.
    void search(Holder d){
        ++nodes;
        int length=9999;
        List branch=0;
        for(List row:req)if(!(row&d.yes)){
            List can=row&~d.no;
            int k=size128(can);
            if(!k)return;
            if(k<length){length=k;branch=can;}
        }
        if(!branch)return terminal(d);
        if(!checks(d,roles|mandatory))return;
        for(List t=branch;t;t&=t-1){
            int p=lidx(t);
            Holder q=d;
            if(merge(q,p))search(q);
            d.no|=lb(p);
        }
        return;
    }
    // Order units by marked pair first, singleton next, and
    // optional contact last. Only required units can force a leaf on.
    void run(B X,B Y,B S,B forced){
        x=X;y=Y;s=S;
        missing=n==12?2*max(0,MIN_UNTOUCHED-int(graph.tri.size())-popcount(y)):0;
        k=0;
        fill(unit,unit+n,0);
        B free=F;
        auto put=[&](B c){
            pieces[k]=c;
            for(B f=c;f;f&=f-1)unit[low(f)]=bit(k);
            free&=~c;
            k++;
        };
        for(B f=y;f;f&=f-1)put(graph.edges[low(f)]);
        for(B f=s;f;f&=f-1)put(bit(low(f)));
        na=k;assert(minL<=na&&na<=9);roles=bit(k)-1;
        alone=free;
        for(B f=free;f;f&=f-1)put(bit(low(f)));
        mandatory=roles;
        for(B f=forced;f;f&=f-1)mandatory|=unit[low(f)];
        Holder d{};d.count=na;
        B adj[n]{};
        fill(opp,opp+n,0);
        for(int i=0;i<k;i++){
            B c=pieces[i];
            d.eq[i]=bit(i);d.ne[i]=0;
            for(B f=c;f;f&=f-1)adj[i]|=graph.g[low(f)];
            for(int j=0;j<i;j++){
                B v=pieces[j];
                if(adj[i]&v){
                    d.no|=lb(ind(i,j));
                    opp[i]|=bit(j);opp[j]|=bit(i);
                    if(i<na)d.no|=lb(ind(i,j)+S0);
                }else if((adj[i]&adj[j])||((c&s)&&(v&s)))d.no|=lb(ind(i,j));
            }
        }

        req.clear();
        nw=nr=no=0;
        for(int i=0;i<nv;i++)if(!(x&~valid[i].hit)){
            B z=obtain(valid[i]);
            B o=roles&~z;
            if(!o)return;
            List row=across(z,o,0)|(equalities(o)<<S0);
            row&=~d.no;
            if(!row)return;
            original[no]=row;misses[no++]=o;
            bool small=false;
            for(List r:req)if(!(r&~row)){small=true;break;}
            if(!small)req.push_back(row);
        }
        ++candidates;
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
        for(B f=(bit(k)-1)&~roles;f;f&=f-1){
            B q=pieces[low(f)];int start=nr;
            for(int i=0;i<nv;i++)if(!(x&~valid[i].hit)&&(valid[i].choice&q))
                append(valid[i],0,q);
            save(start,bit(low(f)));
        }

        ++covered;
        return search(d);
    }
};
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
    if((n==12&&t+p<3)||q>n-minL||unavoidable&~(x|y)||uy&one)return;
#ifdef KS_OMIT_SECOND
    if(t+q>3)return;
#endif
    B can=F&~(ux|uy),opt=can&graph.inside,need=can&~graph.inside;
    if(popcount(need)+max(p,q)>9)return;
    if(!graph.dag(x)||!graph.dag(y))return;
    vector<B>good;
    for(B u:graph.trans)if(graph.meets(u,x|y))good.push_back(u);
    for(B w=opt;;w=(w-1)&opt){
        B s=w|need;
        int z=popcount(s);
        bool sat=z+max(p,q)>9||z+q<minL||z+t+p+q<9;
        if(n==12&&t+(n-z)/2<MIN_UNTOUCHED)sat=true;
#ifdef KS_OMIT_SECOND
        if(z+3-t>9)sat=true;
#endif
        for(B u:good)if((s&u)==s){sat=true;break;}
        if(!sat&&weights(s,x|y)){
            ++marks;
            if(minimal(x,y,s)){
                ++poses;
                static Label labels;
                labels.run(x,y,s,one|(two&graph.inside));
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
    cerr<<"nodes "<<nodes<<" finals "<<finals<<" achieved "<<achieved<<" actual "<<actual;
    cerr<<" candidates "<<candidates<<" covered "<<covered<<" vertices "<<vertices
        <<" after_leaf "<<after_leaf<<" unresolved "<<unresolved;
    cerr<<"\n";
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    while(cin>>graph.g[0]){
        ++graphs;for(int i=1;i<n;i++)cin>>graph.g[i];assert(cin);
        graph.prepare();
#ifdef KS_OMIT_SECOND
        if(graph.tri.size()>3)continue;
#endif
        sym.clear();extend(0,F,true);matrix();
        one=two=0;
        for(int i=0;i<n;i++){
            if(popcount(graph.g[i])==1)one|=bit(i);
            if(popcount(graph.g[i])==2)two|=bit(i);
        }
        solve(0,0,0,0,0);
        if(graphs%1000==0)report();
    }
    assert(cin.eof()&&graphs==(n==9?879:n==10?3839:n==11?20112:126864));
    report();
}
