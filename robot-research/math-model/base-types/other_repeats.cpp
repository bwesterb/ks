// 056bp19 and 056bp20. Read repeat diagrams from other_repeats.py.
// Vertex 0 is the isolated horizontal repeat x.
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
    int mode,misses,n,r,budget;
    bool partners;
    M repeated,rays;
    M g[26]{},row[9]{},occ[26]{},prev[26]{},eligible[26]{},base[26]{};
    B ask=0,witness[26][26]{};
    int a[36],d[36],dup[26][26]{},due[16]{};

    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x)const{
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        if(scanf("%d%d",&mode,&misses)!=2)return false;
        partners=(mode>=10);
        if(partners)mode-=10;
        assert(2<=mode&&mode<=8&&0<=misses&&misses<=4);
        repeated=0;
        for(auto& q:row){assert(scanf("%u",&q)==1);repeated|=q;}
        r=pop(repeated);assert(2<=r&&r<=4&&repeated==b(r)-1);
        int i=r,intersect=0;
        M leaf=0;
        for(int j=0;j<9;j++){
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(row[j]&row[k])++intersect;
            else{
                int e=id(j,k);a[e]=j;d[e]=k;
                bool mate=false;
                for(auto q:row)if((row[j]&q)&&(row[k]&q))mate=true;
                if(!mate)ask|=bb(e);
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);});
        }
        n=i;rays=b(n)-1;
        for(int j=0;j<n;j++){
            base[j]=g[j];
            if(j>=r)prev[j]=row[fst(occ[j])]&(b(j)-1)&~repeated;
            else if((j||partners)&&pop(g[j]&repeated)<=1)leaf|=b(j);
        }
        for(M j=0;j<=repeated;j++)
            each(leaf&~j,[&](int v){due[j]+=pop(occ[v])-1;});
        budget=7-intersect-misses;
        for(int j=0;j<misses;j++){
            int y,z;assert(scanf("%d%d",&y,&z)==2);
            assert(0<=y&&y<z&&z<9&&(ask&bb(id(y,z))));
            ask^=bb(id(y,z));
        }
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
    bool critical(M mark,int slack){
        bool all=true;
        for(M t=rays&~mark;t;t&=t-1){
            int i=fst(t);
            for(M w=(t&(t-1))&g[i]&~base[i];w;w&=w-1){
                int j=fst(w);
                if(choose(rows&~(occ[i]|occ[j]),mark|g[i]|g[j]))continue;
                if(!slack)return false;
                all=false;
                unlink(i,j);
                bool ok=critical(mark,slack-1);
                link(i,j);
                if(ok)return true;
            }
        }
        return all;
    }
    void inspect(M mark,int slack){
        M active=rays&~mark;
        for(int i=partners?0:1;i<n;i++)if(!(g[i]&~base[i]&active)){
            if(partners&&(mark&b(i))&&(g[i]&mark))continue;
            if(i>=r)return;
            for(M t=occ[i];t;t&=t-1)
                if(!(g[i]&repeated&active&~row[fst(t)]))return;
        }
        ++s->trial;
        if(choose(rows,mark))return;
        ++s->fail;
        if(critical(mark,slack)){
            ++s->left;
            printf("left %d %d %d %u %d",mode,misses,n,mark,slack);
            for(int i=0;i<n;i++)printf(" %u",g[i]);
            puts("");
        }
    }
    M forbid(int i)const{
        M z=0;each(g[i],[&](int j){z|=g[j];});return z;
    }
    void add(M mark,M open,int k,int m,int p){
        if(p==1&&k>=3){
            int cost[]={0,0,0,29,27,26,27};
            if(m>=cost[k])inspect(mark,m-cost[k]);
        }else if(p==2&&k>=5){
            int cost=k==5?29:27;
            if(m>=cost)inspect(mark,m-cost);
        }
        if(k>=6||m<=26||(!open))return;
        for(M t=open;t;t&=t-1){
            int i=fst(t);
            int loss=pop((g[i]&~base[i])&~mark);
            if(i<r)loss+=pop(base[i]&repeated&~mark);
            if(loss<1||m-loss<26)continue;
            if(i<r&&(p==2||pop(occ[i])!=2||m-loss<29))continue;
            add(mark|b(i),(t&(t-1))&~forbid(i),k+pop(occ[i]),m-loss,p+(i<r));
        }
    }
    // In the partner cases all private horizontals have exactly
    // one contact. Require a contact joining two horizontals.
    void paired_marks(M mark,M open,int k,bool pair){
        if(pair&&k>=4){
            // The one marked pair supplies neither marked endpoint
            // with an active blocker. Outside it insist on §1.
            inspect(mark,0);
        }
        if(k>=5||!open)return;
        for(M t=open;t;t&=t-1){
            int i=fst(t);
            bool more=g[i]&mark;
            if(pair&&more)continue;
            paired_marks(mark|b(i),(t&(t-1))&~forbid(i),k+1,pair||more);
        }
    }
    void paired_finish(int spare){
        if(spare)return;
        ++s->full;
        M low=0;
        for(int i=r;i<n;i++){
            int d=pop(g[i]&~base[i]);
            if(!d)return;
            if(d==1)low|=b(i);
        }
        ++s->slots;
        paired_marks(1,low&~forbid(0),2,false);
    }

    void finish(int spare){
        if(partners){paired_finish(spare);return;}
        ++s->full;
        for(int i=r;i<n;i++)if(!(g[i]&~base[i]))return;
        ++s->slots;
        add(1,rays&~forbid(0),2,29+spare,1);
    }

    // Fill required contacts. New edges cannot form triangles or
    // squares, and consume all witnesses for their two endpoints.
    void visit(B left,M used,int spare){
        ++s->nodes;
        if(!left){
            if(!due[used&repeated])finish(spare);
            return;
        }
        M avail=0,reach[26]{};
        for(int i=0;i<n;i++)if(!(prev[i]&~used))avail|=b(i);
        if(!partners||(used&1u))avail&=~1u;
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
                    if(dup[i][j]+due[(used|b(i)|b(j))&repeated]>spare)continue;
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
        ++s->roots;visit(ask,0,budget);
    }
};

int main(){
    Stats stats[19][5]{};
    for(;;){
        Layout f{};
        if(!f.read())break;
        f.s=&stats[f.mode+10*f.partners][f.misses];f.run();
    }
    int status=0;
    for(int k=0;k<19;k++)for(int j=0;j<5;j++){
        stats[k][j].print(k,j);
        if(stats[k][j].left)status=1;
    }
    printf("%.3f CPU seconds\n",double(clock())/CLOCKS_PER_SEC);
    return status;
}
