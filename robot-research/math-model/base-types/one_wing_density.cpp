// Companion to 056bp16. Nine rows on 25 vertices, with isolated
// repeats 0 and 1 and two misses among the five singleton rows.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <ctime>
using namespace std;
using M=unsigned;using B=uint64_t;
B bb(int j){return B(1)<<j;}
constexpr M b(int j){return 1u<<j;}
int fst(M t){return __builtin_ctz(t);}
int pop(M t){return __builtin_popcount(t);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
int id(int i,int j){if(i>j)swap(i,j);assert(i!=j);return j*(j-1)/2+i;}
#include "../squared_intervals.hpp"
struct Layout{
    int need=2;
    M g[25]{},row[9]{},occ[25]{}; B ask=0;
    int a[36],d[36],slack=0;
    M prev[25]{},eligible[25]{}; B witness[25][25]{};
    int dup[25][25]{};
    long long nodes=0,full=0,privateOK=0,first=0;
    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x){
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    void init(int pattern){
        int i=2;
        for(int j=0;j<9;j++){
            if(j<4)row[j]|=b(j/2);
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(!(row[j]&row[k])){
                int e=id(j,k);ask|=bb(e);a[e]=j;d[e]=k;
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);prev[v]=row[j]&(b(v)-1)&~3u;});
        }
        assert(i==25&&__builtin_popcountll(ask)==34);
        slack=4-need;
        assert(2<=slack&&slack<=3);
        ask^=bb(id(4,5));
        ask^=bb(id(pattern?6:4,pattern?7:6));
    }
    void check(){
        for(int i=2;i<25;i++)if(pop(g[i])<3)return;
        ++privateOK;
        static cosine::Test tst;
        for(int dep:{1,8,34,64})if(tst.refuted(25,g,dep))return;
        ++first;
    }
    // A proposed extra consumes all pairs of rows containing its
    // endpoints, with one fewer duplicate than the number of such pairs.
    void run(){
        for(int i=0;i<25;i++)for(int j=0;j<i;j++)if(pop(g[i]&g[j])>1)return;
        for(int i=0;i<25;i++){
            M t=block(i);
            for(int j=0;j<i;j++)if(!(t&b(j))&&!(t&g[j])){
                B z=0;
                each(occ[i],[&](int u){each(occ[j],[&](int v){z|=bb(id(u,v));});});
                if(z&~ask)continue;
                eligible[i]|=b(j);eligible[j]|=b(i);
                witness[i][j]=witness[j][i]=z;
                dup[i][j]=dup[j][i]=__builtin_popcountll(z)-1;
            }
        }
        visit(ask,0,slack);
    }
    // Branch on a remaining row pair with fewest possible witnesses.
    // Reserve one duplicate for each repeat still without a row extra.
    void visit(B left,M used,int budget){
        ++nodes;

        if(!left){
            if((3&used)!=3)return;
            ++full;
            check();
            return;
        }
        M avail=0,reach[25]{};
        for(int i=0;i<25;i++)if(!(prev[i]&~used))avail|=b(i);
        int sx[9]{},sy[9]{},q=10;
        for(B req=left;req;req&=req-1){
            int k=__builtin_ctzll(req);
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
int main(){
    for(int pattern=0;pattern<2;pattern++){
        Layout s{};s.init(pattern);s.run();
        printf("%d %lld %lld %lld %lld %.3f\n",pattern,s.nodes,s.full,s.privateOK,s.first,double(clock())/CLOCKS_PER_SEC);
    }
}
