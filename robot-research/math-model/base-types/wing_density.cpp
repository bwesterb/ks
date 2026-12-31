// Companion to 056bp15. Two wings, 27 rays, two repeated row rays.
// Read the unlabelled row patterns produced by wing_density.py.
#ifdef NDEBUG
#error Enable assertions to read the data
#endif
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <ctime>
using namespace std;
using M=unsigned;
constexpr M b(int j){return 1u<<j;}
int fst(M t){return __builtin_ctz(t);}
int pop(M t){return __builtin_popcount(t);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
int id(int i,int j){if(i>j)swap(i,j);assert(i!=j);return j*(j-1)/2+i;}
#include "../squared_intervals.hpp"
struct Layout{
    int need,c,role[8],kind;
    M g[25]{},row[8]{},occ[22]{},ask=0;
    int a[28],d[28],slack=0;
    M prev[22]{},witness[22][22]{},eligible[22]{};
    int dup[22][22]{};
    long long nodes=0,full=0,privateOK=0,first=0;
    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x){
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    // Repeats 0,1. Private row vertices 2..21. Wings (22,23,24), (25,26,24).
    // role j represents the anchor in row j at 22 or 23, or 0 if absent.
    bool read(){
        if(scanf("%d%d%d",&kind,&need,&c)!=3)return false;
        int i=2;
        for(int j=0;j<8;j++){
            assert(scanf("%d",&role[j])==1);
            if(kind==0){if(j<4)row[j]|=b(j/2);}
            else if(j<3)row[j]|=j==0?3:b(j-1);
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(!(row[j]&row[k])){
                int e=id(j,k);ask|=b(e);a[e]=j;d[e]=k;
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);});
        }
        assert(i==22&&pop(ask)==26);
        link(22,23);link(23,24);link(24,22);
        for(int j=0;j<8;j++){
            M slots=row[j]&~3u;
            if(role[j]){
                int x;
                if(kind==0)x=(j<4&&role[j]==role[j^1])?j/2:fst(slots);
                else if(j==0&&role[j]==role[1])x=0;
                else if(j==0&&role[j]==role[2])x=1;
                else if((j==1||j==2)&&role[0]==role[j])x=j-1;
                else x=fst(slots);
                slots&=~b(x);link(x,21+role[j]);
            }
            each(slots,[&](int v){prev[v]=slots&(b(v)-1);});
        }
        int n;assert(scanf("%d",&n)==1);
        slack=c-n+2-(kind?6:5);
        assert(2<=slack&&slack<=3);
        for(int i=0;i<n;i++){
            int u,v;assert(scanf("%d%d",&u,&v)==2);ask^=b(id(u,v));
        }
        return true;
    }
    M active = b(22)-1,extension[27]{};
    int price[22]{};
    // Can we select on all rows, with specified rays unavailable?
    bool choose(M open,M banned)const{
        if(!open)return true;
        M best=0;int len=4;
        for(M t=open;t;t&=t-1){
            M slots=row[fst(t)]&~banned;
            int k=pop(slots);if(!k)return false;
            if(k<len)len=k,best=slots;
        }
        for(M t=best;t;t&=t-1){
            int x=fst(t);
            if(choose(open&~occ[x],banned|g[x]))return true;
        }
        return false;
    }
    static bool square(const M* h){
        for(int i=1;i<27;i++)for(int j=0;j<i;j++)if(pop(h[i]&h[j])>1)return true;
        return false;
    }
    long long left=0,partial=0,choices=0;
    // Necessary lower bounds when two repairs are available at pole 25.
    void augment(M anchored,int m,int d){
        int need[]={100,30,29,27,26,27};
        if(m<need[d]||(d==4&&(anchored&3u)==3u&&m<29))return;
        ++choices;
        // Such a colouring sets 24 to zero, choosing 25 and either 22 or 23.
        if(choose(255,g[22]|anchored)||choose(255,g[23]|anchored))return;
        auto put=[&](int i,int j){extension[i]|=b(j);extension[j]|=b(i);};
        copy_n(g,25,extension);extension[25]=extension[26]=0;
        put(24,25);put(24,26);put(25,26);
        each(anchored,[&](int i){put(i,25);});
        if(square(extension))return;
        ++partial;
        static cosine::Test tst;
        for(int depth:{1,8,34,64})if(tst.refuted(27,extension,depth))return;
        ++left;
    }
    // A set of anchors at 25 avoids all other anchors, adjacent pairs
    // and pairs with any common perpendicular already present.
    void targets(M selected,M avail,int m,int d){
        if(selected)augment(selected,m,d);
        for(M t=avail;t;t&=t-1){
            int i=fst(t);
            int k=pop(occ[i]);
            if(d+k>5||m-price[i]<26)continue;
            targets(selected|b(i),(t&(t-1))&~block(i),m-price[i],d+k);
        }
    }
    // Each private slot and each repeated ray must have a row extra.
    // price[i] counts distinct contacts incident to i, including the
    // repeated-repeated mate edge when those rays have a common row.
    void check(){
        int seen=0;
        M eligible=active&~(g[22]|g[23]);
        for(int i=0;i<22;i++){
            int more=pop(g[i]&active)-2*pop(occ[i]);
            if(more<1)return;
            price[i]=more+(kind&&i<2);
            seen+=price[i];
        }
        assert(seen%2==0);
        ++privateOK;
        static cosine::Test tst;
        if(tst.refuted(25,g,1))return;
        ++first;
        targets(0,eligible,seen/2+c,0);
    }

    // Every extra edge witnesses all pairs of rows containing its
    // endpoints. In kind 1, pair (1,2) already has its witness (0,1).
    void run(){
        for(int i=0;i<25;i++)for(int j=0;j<i;j++)if(pop(g[i]&g[j])>1)return;
        for(int i=0;i<22;i++){
            M t=block(i);
            for(int j=0;j<i;j++)if(!(t&b(j))&&!(t&g[j])){
                M z=0;
                each(occ[i],[&](int u){each(occ[j],[&](int v){z|=b(id(u,v));});});
                if(z&~ask)continue;
                eligible[i]|=b(j);eligible[j]|=b(i);
                witness[i][j]=witness[j][i]=z;
                dup[i][j]=dup[j][i]=pop(z)-1;
            }
        }
        if(kind){
            if(!(ask&b(id(1,2))))return;
            ask^=b(id(1,2));
        }
        visit(ask,0,slack);
    }
    // Branch on a remaining row pair with fewest possible witnesses.
    // Reserve one duplicate for each repeat still without a row extra.
    void visit(M left,M used,int budget){
        ++nodes;

        if(!left){
            if((3&used)!=3)return;
            ++full;
            check();
            return;
        }
        M avail=0,reach[22]{};
        for(int i=0;i<22;i++)if(!(prev[i]&~used))avail|=b(i);
        int sx[9]{},sy[9]{},q=10;
        for(M req=left;req;req&=req-1){
            int k=fst(req);
            int x[9],y[9],n=0;
            for(M t=row[a[k]]&avail;t;t&=t-1){
                int i=fst(t);
                if(!reach[i])reach[i]=block(i);
                for(M w=row[d[k]]&avail&eligible[i];w;w&=w-1){
                    int j=fst(w);
                    if(witness[i][j]&~left)continue;
                    if((reach[i]&b(j))||(reach[i]&g[j]))continue;
                    if(dup[i][j]+pop(3&~(used|b(i)|b(j)))>budget)continue;
                    x[n]=i;y[n++]=j;
                }
            }
            if(!n)return;
            if(n<q){
                q=n;copy_n(x,n,sx);copy_n(y,n,sy);
            }
        }
        for(int h=0;h<q;h++){
            int i=sx[h],j=sy[h];
            link(i,j);
            visit(left^witness[i][j],used|b(i)|b(j),budget-dup[i][j]);
            unlink(i,j);
        }
    }
};
int main(int argc,char**argv){
    for(int id=1;;id++){
        Layout s{};if(!s.read())return 0;
        if(argc>=2&&s.need!=atoi(argv[1]))continue;
        if(argc>=3&&id!=atoi(argv[2]))continue;
        s.run();
        printf("%d %d %d %d %lld %lld %lld %lld %lld %lld %lld %.3f\n",id,s.kind,s.need,s.c,s.nodes,s.full,s.privateOK,s.first,s.choices,s.partial,s.left,double(clock())/CLOCKS_PER_SEC);
        fflush(stdout);
    }
}
