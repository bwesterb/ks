#include "dense_signs.hpp"
// 056bp21. Read repeat layouts and missing contacts from dense_layouts.py.
#ifdef NDEBUG
#error Enable assertions for input checks
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <ctime>
using namespace std;

using M=uint32_t;
using B=uint64_t;
constexpr M b(int j){return M(1)<<j;}
constexpr B bb(int j){return B(1)<<j;}
int fst(M t){return __builtin_ctz(t);}
int pop(M t){return __builtin_popcount(t);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
int id(int i,int j){if(i>j)swap(i,j);assert(i!=j);return j*(j-1)/2+i;}

struct Stats{
    long long forms=0,nodes=0,full=0;
    void print(int mode,int j)const{
        if(forms)printf("%d %d %lld %lld %lld\n",mode,j,forms,nodes,full);
    }
};

struct Layout{
    Stats *s;Signs parity;
    int mode,misses,n,r,budget;
    M repeated;
    M g[26]{},row[9]{},occ[26]{},prev[26]{},eligible[26]{},base[26]{};
    B ask=0,witness[26][26]{};
    int a[36],d[36],dup[26][26]{};

    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x)const{
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        if(scanf("%d%d%d",&mode,&misses,&budget)!=3)return false;
        assert(0<=mode&&mode<=46&&0<=misses&&misses<=4);
        repeated=0;
        for(auto& q:row){assert(scanf("%u",&q)==1);repeated|=q;}
        r=pop(repeated);assert(1<=r&&r<=6&&repeated==b(r)-1);
        int i=r;
        for(int j=0;j<9;j++){
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(!(row[j]&row[k])){
                int e=id(j,k);a[e]=j;d[e]=k;
                bool mate=false;
                for(auto q:row)if((row[j]&q)&&(row[k]&q))mate=true;
                if(!mate)ask|=bb(e);
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);});
        }
        n=i;assert(n<=25);
        for(int j=0;j<n;j++){
            base[j]=g[j];
            if(j>=r)prev[j]=row[fst(occ[j])]&(b(j)-1)&~repeated;
        }
        assert(parity.init(n,occ,base,row,g));
        for(int j=0;j<misses;j++){
            int y,z;assert(scanf("%d%d",&y,&z)==2);
            assert(0<=y&&y<z&&z<9&&(ask&bb(id(y,z))));
            ask^=bb(id(y,z));
        }
        return true;
    }

    void finish(int spare){
        ++s->full;
        printf("left %d %d %d %d",mode,misses,n,30+spare);
        for(int i=0;i<n;i++)printf(" %u",g[i]);
        puts("");
    }

    // Fill required contacts. New edges cannot form triangles or
    // squares, and consume all witnesses for their two endpoints.
    void visit(B left,M used,int spare){
        ++s->nodes;
        if(!left){
            finish(spare);
            return;
        }
        M avail=0,reach[26]{};
        for(int i=0;i<n;i++)if(!(prev[i]&~used))avail|=b(i);

        int sx[9]{},sy[9]{},q=10;
        for(B req=left;req;req&=req-1){
            int k=__builtin_ctzll(req);
            int x[9],y[9],len=0;
            for(M t=row[a[k]]&avail;t;t&=t-1){
                int i=fst(t);
                if(!reach[i])reach[i]=block(i);
                for(M w=row[d[k]]&avail&eligible[i];w;w&=w-1){
                    int j=fst(w);
                    if(witness[i][j]&~left)continue;
                    if((reach[i]&b(j))||(reach[i]&g[j]))continue;
                    if(dup[i][j]>spare)continue;
                    x[len]=i;y[len++]=j;
                }
            }
            if(!len)return;
            if(len<q){
                q=len;copy_n(x,len,sx);copy_n(y,len,sy);
            }
        }
        for(int h=0;h<q;h++){
            int i=sx[h],j=sy[h];
            link(i,j);
            int save=parity.pos;
            if(parity.insert(i,j))visit(left^witness[i][j],used|b(i)|b(j),spare-dup[i][j]);
            parity.back(save);
            unlink(i,j);
        }
    }

    void run(){
        ++s->forms;
        for(int i=0;i<n;i++){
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
        visit(ask,0,budget);
    }
};

int main(){
    Stats stats[47][5]{};
    for(;;){
        Layout f{};
        if(!f.read())break;
        f.s=&stats[f.mode][f.misses];f.run();
    }
    int status=0;
    for(int k=0;k<47;k++)for(int j=0;j<5;j++){
        stats[k][j].print(k,j);
        if(stats[k][j].full)status=1;
    }
    printf("%.3f CPU seconds\n",double(clock())/CLOCKS_PER_SEC);
    return status;
}
