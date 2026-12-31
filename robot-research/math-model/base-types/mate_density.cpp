// 056bp17. Read the one-repeat cases from mate_density.py.
// Vertices 0=x, 1,2=U, 3,4=V, 5,6,7=Z, 8,9,10=W with 10=u.
// The other rows occupy 11 through 25. Vertex 26 marks the pole v.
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
constexpr M rays=b(26)-1;
constexpr M rows=b(9)-1;
int fst(M t){return __builtin_ctz(t);}
int pop(M t){return __builtin_popcount(t);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
int id(int i,int j){if(i>j)swap(i,j);assert(i!=j);return j*(j-1)/2+i;}

struct Stats{
    long long forms=0,roots=0,nodes=0,full=0,slots=0;
    long long sets[5]{},fail[5]{},left[5]{};
    void report(int j)const{
        printf("%d %lld %lld %lld %lld %lld\n",j,forms,roots,nodes,full,slots);
        for(int i=0;i<5;i++)if(sets[i])
            printf("  %d %lld %lld %lld\n",i,sets[i],fail[i],left[i]);
    }
};

struct Layout{
    int misses;
    Stats *s;
    M g[27]{},row[9]{},occ[26]{},prev[26]{};
    B ask=0;
    int a[36],d[36];
    M hits[6]{},bits[6]{},fixed=0,anchors=0;

    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x)const{
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        if(scanf("%d",&misses)!=1)return false;
        assert(misses==4||misses==5);
        int i=1;
        for(int j=0;j<9;j++){
            if(j<2)row[j]|=b(0);
            while(pop(row[j])<3)row[j]|=b(i++);
            for(int k=0;k<j;k++)if(!(row[j]&row[k])){
                int e=id(j,k);ask|=bb(e);a[e]=j;d[e]=k;
            }
            each(row[j],[&](int v){g[v]|=row[j]^b(v);occ[v]|=b(j);});
        }
        assert(i==26&&__builtin_popcountll(ask)==35);
        for(int h=0;h<misses;h++){
            int u,v;assert(scanf("%d%d",&u,&v)==2);
            assert(0<=u&&u<v&&3<=v&&v<9&&(ask&bb(id(u,v))));
            ask^=bb(id(u,v));
        }
        // hits[k] gives the subset of the two X rows meeting row 3+k.
        fixed=b(5)|b(10)|31;
        for(int i=0;i<2;i++)for(int j=2;j<9;j++)if(ask&bb(id(i,j))){
            ask^=bb(id(i,j));
            if(j>2){
                hits[j-3]|=b(i);
                fixed|=b(3*j-1+i);
            }
        }
        link(0,5);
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

    // Test whether each active contact has an assignment violating
    // just that contact. With one unit of slack, also allow deletion
    // of any one contact whose deletion preserves impossibility.
    bool critical(M mark,int slack){
        M active=rays&~mark;
        bool all=true;
        for(M t=active;t;t&=t-1){
            int i=fst(t);
            for(M w=(t&(t-1))&g[i];w;w&=w-1){
                int j=fst(w);
                if(occ[i]&occ[j])continue;
                if(choose(rows&~(occ[i]|occ[j]),mark|g[i]|g[j]))continue;
                if(!slack)return false;
                all=false;
                unlink(i,j);
                bool ok=critical(mark,0);
                link(i,j);
                if(ok)return true;
            }
        }
        return all;
    }

    void test(int role,M mark,int slack){
        ++s->sets[role];
        if(choose(rows,mark))return;
        ++s->fail[role];
        if(!critical(mark,slack))return;
        ++s->left[role];
    }

    // Four misses, x unmarked. Add three or four ordinary slots
    // with just one row contact each, at pairwise distance >= 3.
    void private_marks(M mark,M open){
        if(pop(mark)>=4)test(2,mark,0);
        if(pop(mark)==5||pop(mark|open)<4)return;
        for(M t=open;t;t&=t-1){
            int i=fst(t);
            private_marks(mark|b(i),(t&(t-1))&~block(i));
        }
    }

    void finish(){
        ++s->full;
        if(misses==4){
            M low=0;
            for(int i=1;i<26;i++){
                int z=pop(g[i]);
                if(z<3&&i!=10)return;
                if(z==3)low|=b(i);
            }
            ++s->slots;
            M mark=b(0)|b(10);
            test(0,mark,0);
            for(int k=1;k<6;k++){
                int i=10+3*k;
                if(!bits[k]&&pop(g[i])<=4)test(1,mark|b(i),4-pop(g[i]));
            }
            private_marks(b(10),low&~block(10));
        }else{
            M active=rays&~anchors;
            for(int i=1;i<26;i++){
                if(anchors&b(i)){
                    if(i!=10&&pop(g[i]&active)!=3)return;
                }else if(!(g[i]&active&~row[fst(occ[i])]))return;
            }
            ++s->slots;
            test(pop(anchors),anchors,0);
        }
    }

    // Fill each remaining pair of singleton rows. Use fresh slots
    // in order. Each new edge must avoid triangles and squares.
    void visit(B left,M used){
        ++s->nodes;
        if(!left){finish();return;}
        if(misses==5&&__builtin_popcountll(left)<=9&&
           __builtin_popcountll(left)%3==0&&!critical(anchors,0))return;

        M avail=0,reach[26]{};
        for(int i=0;i<26;i++)if(!(prev[i]&~used))avail|=b(i);
        avail&=~b(10);
        each(anchors&~(1u|b(10)),[&](int i){if(pop(g[i])>=4)avail&=~b(i);});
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

    void start(M mark){
        ++s->roots;
        anchors=mark;
        each(mark,[&](int i){link(i,26);});
        M placed=fixed|mark;
        for(int k=2;k<9;k++){
            M fresh=row[k]&~placed;
            each(row[k],[&](int i){prev[i]=(placed&b(i))?0:fresh&(b(i)-1);});
        }
        visit(ask,placed);
        each(mark,[&](int i){unlink(i,26);});
    }

    // For rows meeting both X rows, the two bits identify the U,V
    // slots. A missing contact has bit 0 as a placeholder. Fix the
    // first use of each axis at 0 by swapping its two private slots.
    void indices(int j,M past){
        if(j<6){
            for(M m=0;m<4;m++){
                if(m&~(past&hits[j]))continue;
                bool ok=true;
                for(int h=0;h<j;h++){
                    if(hits[h]!=3||hits[j]!=3)continue;
                    // If W and this row both have indices 00, W has
                    // no slot left which can serve their contact.
                    if(!h&&!m&&(ask&bb(id(3,3+j))))ok=false;
                    for(int t=0;t<h;t++){
                        if(hits[t]!=3||((m^bits[h])|(m^bits[t]))==3)continue;
                        B r=bb(id(3+j,3+h))|bb(id(3+j,3+t))|bb(id(3+h,3+t));
                        if(!(r&~ask))ok=false;
                    }
                }
                if(!ok)continue;
                bits[j]=m;
                if(hits[j]&1)link(1+(m&1),8+3*j);
                if(hits[j]&2)link(3+(m>>1),9+3*j);
                indices(j+1,past|hits[j]);
                if(hits[j]&2)unlink(3+(m>>1),9+3*j);
                if(hits[j]&1)unlink(1+(m&1),8+3*j);
            }
            return;
        }
        M used=0;for(int k=0;k<6;k++)used|=bits[k];if(used!=3)return;
        if(misses==4){
            M code=0;
            for(int k=1;k<6;k++)code|=bits[k]<<(2*k-2);
            M swap=((code&341)<<1)|((code&682)>>1);
            if(code<=swap)start(0);
            return;
        }
        // At five misses x and u are marked, plus one or two of the
        // five rows after W. The marked rows meeting both X rows use
        // matching indices and must miss one another.
        for(int mask=3;mask<64;mask+=2){
            if(pop(mask)>3)continue;
            M mark=1;int old=-1,ready=0;bool ok=true;
            for(int k=0;k<6;k++)if(mask&b(k)){
                mark|=b(10+3*k);
                if(hits[k]!=3)continue;
                if(old>=0&&(bits[k]!=bits[old]||(ask&bb(id(3+k,3+old)))))ok=false;
                old=k;++ready;
            }
            if(ok&&ready<=2)start(mark);
        }
    }
};

int main(){
    Stats stats[2]{};
    for(;;){
        Layout f{};
        if(!f.read())break;
        f.s=&stats[f.misses-4];++f.s->forms;
        f.indices(0,0);
    }
    for(int k=0;k<2;k++)stats[k].report(k+4);
    printf("%.3f CPU seconds\n",double(clock())/CLOCKS_PER_SEC);
}
