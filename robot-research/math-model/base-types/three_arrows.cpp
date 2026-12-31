// Companion to 056bp15. One wing, 27 rays, directed cycle on three
// isolated repeats 0,1,2. The remaining vertices 3..23 are private.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <ctime>
#include <cstdint>
using namespace std;
using M=unsigned;using S=uint64_t;
constexpr M b(int j){return 1u<<j;}
constexpr S sb(int j){return S(1)<<j;}
int fst(M t){return __builtin_ctz(t);}
int pop(M t){return __builtin_popcount(t);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
int id(int i,int j){if(i>j)swap(i,j);assert(i!=j);return j*(j-1)/2+i;}
struct Layout{
    M g[24]{},row[9]{},prev[24]{};
    int a[36],d[36],home[24]{};
    long long roots=0,nodes=0,full=0;
    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x){
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    void run(){
        S ask=0;
        int n=3;
        for(int i=0;i<9;i++){
            if(i<6)row[i]|=b(i/2);
            while(pop(row[i])<3)row[i]|=b(n++);
            each(row[i],[&](int p){g[p]|=row[i]^b(p);home[p]=i;prev[p]=row[i]&(b(p)-1)&~7u;});
            for(int j=0;j<i;j++)if(!(row[i]&row[j])){
                int k=id(i,j);ask|=sb(k);a[k]=i;d[k]=j;
            }
        }
        assert(n==24&&__builtin_popcountll(ask)==33);
        join(0,ask,0);
    }
    // The sole extra of repeat x hits the first row of the next repeat.
    void join(int x,S left,M used){
        if(x==3){++roots;visit(left,used);return;}
        M r=block(x);
        for(int i=3;i<24;i++){
            if(home[i]!=2*((x+1)%3))continue;
            if((prev[i]&~used)||(r&b(i))||(r&g[i]))continue;
            S t=sb(id(2*x,home[i]))|sb(id(2*x+1,home[i]));
            if(t&~left)continue;
            link(x,i);join(x+1,left^t,used|b(i));unlink(x,i);
        }
    }
    // Every other contact joins two private slots. Choose a remaining
    // row pair with fewest options, using fresh slots in order.
    void visit(S left,M used){
        ++nodes;
        if(!left){++full;return;}
        M avail=0,reach[24]{};
        for(int i=3;i<24;i++)if(!(prev[i]&~used))avail|=b(i);
        int sx[9]{},sy[9]{},q=10,edge=-1;
        for(S req=left;req;req&=req-1){
            int k=__builtin_ctzll(req);
            int x[9],y[9],n=0;
            for(M t=row[a[k]]&avail;t;t&=t-1){
                int i=fst(t);
                if(!reach[i])reach[i]=block(i);
                for(M w=row[d[k]]&avail;w;w&=w-1){
                    int j=fst(w);
                    if((reach[i]&b(j))||(reach[i]&g[j]))continue;
                    x[n]=i;y[n++]=j;
                }
            }
            if(!n)return;
            if(n<q)q=n,copy_n(x,n,sx),copy_n(y,n,sy),edge=k;
        }
        for(int h=0;h<q;h++){
            int i=sx[h],j=sy[h];
            link(i,j);visit(left^sb(edge),used|b(i)|b(j));unlink(i,j);
        }
    }
};
int main(){
    Layout s{};s.run();
    printf("%lld %lld %lld %.3f\n",s.roots,s.nodes,s.full,double(clock())/CLOCKS_PER_SEC);
}
