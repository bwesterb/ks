// 056bp18. Read cases from horizontal_slots.py.
// Vertex 0 is the repeat x. The extra vertex 26, when used, is v.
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
constexpr M rows=b(9)-1;
int fst(M t){return __builtin_ctz(t);}
int pop(M t){return __builtin_popcount(t);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
int id(int i,int j){if(i>j)swap(i,j);assert(i!=j);return j*(j-1)/2+i;}

struct Stats{
    long long forms=0,roots=0,nodes=0,full=0,slots=0,trial=0,fail=0,left=0;
    void print(int mode,int j)const{
        if(forms)printf("%d %d %lld %lld %lld %lld %lld %lld %lld %lld\n",
                        mode,j,forms,roots,nodes,full,slots,trial,fail,left);
    }
};

struct Layout{
    Stats *s;
    int mode,misses,n,r,u,budget;
    M repeated,rays,leaf;
    M g[27]{},row[9]{},occ[26]{},prev[26]{},eligible[26]{};
    B ask=0,witness[26][26]{};
    int a[36],d[36],dup[26][26]{};

    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x)const{
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        int w;
        if(scanf("%d%d%d",&mode,&misses,&w)!=3)return false;
        assert(0<=mode&&mode<=4&&0<=misses&&misses<=4&&2<=w&&w<9);
        r=max(1,mode);n=27-r;
        repeated=b(r)-1;rays=b(n)-1;
        leaf=mode==4?11:repeated;
        int p4[]={1,1,2,6,12,8,0,0,0};
        int i=r;
        for(int j=0;j<9;j++){
            if(mode==4)row[j]=p4[j];
            else if(j<2*r)row[j]|=b(j/2);
            if(j==w)u=i;
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(!(row[j]&row[k])){
                int e=id(j,k);ask|=bb(e);a[e]=j;d[e]=k;
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);});
        }
        assert(i==n&&__builtin_popcountll(ask)==36-r);
        for(int j=0;j<misses;j++){
            int y,z;assert(scanf("%d%d",&y,&z)==2);
            assert(0<=y&&y<z&&z<9&&(ask&bb(id(y,z))));
            ask^=bb(id(y,z));
        }
        if(mode<2){
            // The one extra at x ends in slot 5 of row 2. The two
            // X rows meet each of the six further singleton rows.
            for(int i=0;i<2;i++)for(int j=2;j<9;j++)ask^=bb(id(i,j));
            link(0,5);
            u=mode?10:7;
            if(mode==1){
                // The two private horizontal slots are perpendicular.
                ask^=bb(id(3,4));
                link(10,13);
                link(13,26);
            }
            budget=0;
        }else{
            // The two mandatory mate contacts of the path in case 4.
            if(mode==4)ask^=bb(id(2,4))|bb(id(3,5));
            for(int j=r;j<n;j++)
                prev[j]=row[fst(occ[j])]&(b(j)-1)&~(repeated|b(u));
            budget=7-r-misses;
        }
        if(mode!=0){link(0,26);link(u,26);}
        return true;
    }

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
    // A contact outside all bases is necessary only if its two ends
    // can be selected while all other constraints hold.
    bool critical(M mark)const{
        for(M t=rays&~mark;t;t&=t-1){
            int i=fst(t);
            for(M w=(t&(t-1))&g[i];w;w&=w-1){
                int j=fst(w);
                if(occ[i]&occ[j])continue;
                if(!choose(rows&~(occ[i]|occ[j]),mark|g[i]|g[j]))return false;
            }
        }
        return true;
    }
    void inspect(M mark){
        ++s->trial;
        if(choose(rows,mark))return;
        ++s->fail;
        if(critical(mark))++s->left;
    }
    void add(M mark,M open,int need){
        if(!need||need==-1)inspect(mark);
        if(need==-1||pop(open)<need)return;
        for(M t=open;t;t&=t-1){
            int i=fst(t);
            add(mark|b(i),(t&(t-1))&~block(i),need-1);
        }
    }
    void finish(){
        ++s->full;
        M low=0;
        for(int i=r;i<n;i++)if(i!=u){
            int k=pop(g[i]&rays);
            if(k<3)return;
            if(k==3)low|=b(i);
        }
        ++s->slots;
        if(mode==0)add(b(u),low&~block(u),3);
        else if(mode==1){
            if(pop(g[13]&rays)==4)inspect(1|b(10)|b(13));
        }else add(1|b(u),low&~(block(0)|block(u)),1);
    }

    // Fill required contacts. New edges cannot form triangles or
    // squares, and consume all witnesses for their two endpoints.
    void visit(B left,M used,int spare){
        ++s->nodes;
        if(!left){
            if((leaf&used)==leaf&&!spare)finish();
            return;
        }
        M avail=0,reach[26]{};
        for(int i=0;i<n;i++)if(!(prev[i]&~used))avail|=b(i);
        avail&=~b(u);
        if(used&1)avail&=~1u;
        if(mode==1&&pop(g[13])>=5)avail&=~b(13);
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
                    if(dup[i][j]+pop(leaf&~(used|b(i)|b(j)))>spare)continue;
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
            visit(left^witness[i][j],used|b(i)|b(j),spare-dup[i][j]);
            unlink(i,j);
        }
    }

    // Cases 0 and 1. Complete singleton rows 3..8 hit U,V slots
    // indicated by the two bits of idx. Normalize the first row to 00.
    void indices(){
        for(M code=0;code<1024;code++){
            M sw=((code&341)<<1)|((code&682)>>1);
            if(code>sw||!(code&341)||!(code&682))continue;
            int idx[6]{};
            for(int j=1;j<6;j++)idx[j]=(code>>(2*j-2))&3;
            if(mode==1&&idx[1])continue;
            bool ok=true;
            B contacts=ask|(mode==1?bb(id(3,4)):0);
            for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
                if(((idx[i]^idx[j])|(idx[i]^idx[k]))==3)continue;
                B t=bb(id(3+i,3+j))|bb(id(3+i,3+k))|bb(id(3+j,3+k));
                if(!(t&~contacts))ok=false;
            }
            if(!ok)continue;
            ++s->roots;
            for(int j=0;j<6;j++){
                link(1+(idx[j]&1),8+3*j);
                link(3+(idx[j]>>1),9+3*j);
            }
            if(mode==1)prev[7]=b(6);
            visit(ask,1,0);
            for(int j=0;j<6;j++){
                unlink(1+(idx[j]&1),8+3*j);
                unlink(3+(idx[j]>>1),9+3*j);
            }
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
        if(mode<2)indices();
        else {++s->roots;visit(ask,0,budget);}
    }
};

int main(){
    Stats stats[5][5]{};
    for(;;){
        Layout f{};
        if(!f.read())break;
        f.s=&stats[f.mode][f.misses];f.run();
    }
    for(int k=0;k<5;k++)for(int j=0;j<5;j++)stats[k][j].print(k,j);
    printf("%.3f CPU seconds\n",double(clock())/CLOCKS_PER_SEC);
}
