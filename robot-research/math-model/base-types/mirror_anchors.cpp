// Companion to 056bp16. The repeated x is vertex 0, and v is vertex
// 26. The sole extra of x goes to 5 in row 2. The two reflected
// rows 3,4 have 10,13 anchored at v. Input from mirror_anchors.py.
#ifdef NDEBUG
#error Enable assertions to read the data
#endif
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
struct Layout{
    static constexpr int c=26;
    M g[27]{},row[9]{},occ[26]{}; B ask=0;
    int a[36],d[36];
    M prev[26]{};
    long long nodes=0,full=0,privateOK=0,first=0;
    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x){
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        int firstEnd;
        if(scanf("%d",&firstEnd)!=1)return false;
        int i=1;
        for(int j=0;j<9;j++){
            if(j<2)row[j]|=b(0);
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(!(row[j]&row[k])){
                int e=id(j,k);ask|=bb(e);a[e]=j;d[e]=k;
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);prev[v]=row[j]&(b(v)-1)&~1u;});
        }
        assert(i==c&&__builtin_popcountll(ask)==35);
        ask^=bb(id(3,4));
        for(int i=0;i<3;i++){
            int u=firstEnd,v;if(i)assert(scanf("%d",&u)==1);
            assert(scanf("%d",&v)==1);ask^=bb(id(u,v));
        }
        for(int i=0;i<2;i++)for(int j=2;j<9;j++)ask^=bb(id(i,j));
        link(0,5);link(0,26);link(10,26);link(13,26);
        return true;
    }
    long long left=0,choices=0;
    // Choose the available slot of a remaining row with fewest choices.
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
    // At equality each contact of two active vertices is necessary.
    // To test it, force both ends and satisfy all other rows.
    void check(){
        for(int i=1;i<c;i++)if(pop(g[i]&((1u<<26)-1))<3)return;
        ++privateOK;
        M anchors=b(0)|b(10)|b(13);
        if(choose(511,anchors))return;
        ++first;
        M active=(b(26)-1)&~anchors;
        for(M t=active;t;t&=t-1){
            int i=fst(t);
            for(M w=(t&(t-1))&g[i];w;w&=w-1){
                int j=fst(w);
                if(occ[i]&occ[j])continue;
                if(!choose(511&~(occ[i]|occ[j]),anchors|g[i]|g[j]))return;
            }
        }
        ++left;
    }
    // The four remaining rows each hit one slot in each repeated
    // row. These indices are the two bits of a colour. Swapping the
    // two bits simultaneously exchanges the repeated rows.
    void run(){
        for(int col=0;col<256;col++){
            int sym=((col&85)<<1)|((col&170)>>1);
            if(col>sym||!(col&85)||!(col&170))continue;
            for(int j=0;j<6;j++){
                int m=j<2?0:(col>>(2*j-4)&3);
                link(1+(m&1),8+3*j);link(3+(m>>1),9+3*j);
            }
            // Rows agreeing on one bit may not contain a contact triangle.
            bool ok=true;
            int bits[6]{};
            for(int j=2;j<6;j++)bits[j]=(col>>(2*j-4))&3;
            for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
                if(((bits[i]^bits[j])|(bits[i]^bits[k]))==3)continue;
                B t=bb(id(3+i,3+j))|bb(id(3+i,3+k))|bb(id(3+j,3+k));
                if(!(t&~ask))ok=false;
            }
            choices+=ok;
            if(ok)visit(ask,(b(26)-1)^b(6)^b(7));
            for(int j=0;j<6;j++){
                int m=j<2?0:(col>>(2*j-4)&3);
                unlink(1+(m&1),8+3*j);unlink(3+(m>>1),9+3*j);
            }
        }
    }
    // Branch on a remaining row pair with fewest possible witnesses.
    void visit(B left,M used){
        ++nodes;

        if(!left){
            ++full;
            check();
            return;
        }
        M avail=0,reach[26]{};
        for(int i=0;i<c;i++)if(!(prev[i]&~used))avail|=b(i);
        // Both private anchors have precisely one extra to another row.
        if(pop(g[10])>=4)avail&=~b(10);
        if(pop(g[13])>=4)avail&=~b(13);
        int sx[9]{},sy[9]{},q=10,e=-1;
        for(B req=left;req;req&=req-1){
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
            if(n<q){
                q=n;e=k;copy_n(x,n,sx);copy_n(y,n,sy);
            }
        }
        for(int h=0;h<q;h++){
            int i=sx[h],j=sy[h];
            link(i,j);
            visit(left^bb(e),used|b(i)|b(j));
            unlink(i,j);
        }
    }
};
int main(){
    for(int id=1;;id++){
        Layout s{};if(!s.read())return 0;
        s.run();
        printf("%d %lld %lld %lld %lld %lld %lld %.3f\n",id,s.choices,s.nodes,s.full,s.privateOK,s.first,s.left,double(clock())/CLOCKS_PER_SEC);
    }
}
