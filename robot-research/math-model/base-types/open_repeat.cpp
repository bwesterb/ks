// 056bp19 and 056bp20. Read miss sets and symmetries from open_repeat.py.
// Vertices 0=x, 1,2=U, 3,4=V. Singleton rows occupy 5 through 25.
// The extra vertex 26 is the prescribed pole v.
#ifdef NDEBUG
#error Enable assertions for input checks
#endif
#include "../squared_intervals.hpp"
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
    long long sets[6]{},fail[6]{},trial[6]{},left[6]{};
    void report(int mode,int j)const{
        printf("%d %d %lld %lld %lld %lld %lld\n",mode,j,forms,roots,nodes,full,slots);
        for(int i=0;i<6;i++)if(sets[i])
            printf("  %d %lld %lld %lld %lld\n",i,sets[i],fail[i],trial[i],left[i]);
    }
};

struct Layout{
    int mode,misses;
    Stats *s;
    M g[27]{},row[9]{},occ[26]{},prev[26]{};
    B ask=0;
    int a[36],d[36];
    M hits[7]{},bits[7]{},fixed=0,anchors=0;
    int sym[10080][8],ng=0;
    M active,bare=0;
    B match[26][26];
    int zone[26];
    // A bit for each pattern of projection reversals at singleton
    // rows. The first is fixed and rows with no indexed slot need
    // no actual reversal.
    B sign(int i)const{
        int k=(i-5)/3;if(!k)return 0;
        B p[]={0,0xaaaaaaaaaaaaaaaaull,0xccccccccccccccccull,0xf0f0f0f0f0f0f0f0ull,
             0xff00ff00ff00ff00ull,0xffff0000ffff0000ull,0xffffffff00000000ull};
        return p[k];
    }
    // Even codes are the rays in the projected X bases and their
    // negatives. Odd codes stand for intervening open sectors.
    void signs(){
        fill(zone,zone+26,-1);
        for(int k=0;k<7;k++){
            int i=5+3*k;
            if(hits[k]&1)zone[i]=4*(1-(bits[k]&1));
            if(hits[k]&2)zone[i+1]=2+4*(1-(bits[k]>>1));
            if(hits[k]==3){
                int d=(zone[i+1]-zone[i]+16)%16;
                if(d==2||d==14)zone[i+1]+=8;
                d=(zone[i+1]-zone[i]+16)%16;
                assert(d==6||d==10);
                zone[i+2]=(zone[i]+(d==6?11:5))%16;
            }
        }
        for(int i=5;i<26;i++)for(int j=5;j<26;j++){
            match[i][j]=~B(0);
            if(zone[i]<0||zone[j]<0)continue;
            int d=(zone[i]-zone[j]+16)%16;
            if(d==4||d==12){
                if(!(zone[i]&1))match[i][j]=0;
            }else{
                B neg=sign(i)^sign(j);
                match[i][j]=(d>4&&d<12)?~neg:neg;
            }
        }
    }

    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x)const{
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        if(scanf("%d%d",&mode,&misses)!=2)return false;
        assert((mode==0&&4<=misses&&misses<=6)||(mode==1&&misses==4)||
               (mode==2&&4<=misses&&misses<=5));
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
            assert(0<=u&&u<v&&2<=v&&v<9&&(ask&bb(id(u,v))));
            ask^=bb(id(u,v));
        }
        assert(scanf("%d",&ng)==1&&ng>=1&&ng<=10080);
        for(int i=0;i<ng;i++)for(auto& x:sym[i])assert(scanf("%d",&x)==1);
        // Mode 0 has no extra at x. In modes 1 and 2, the
        // extra at x ends in slot 7 of the first singleton Z.
        fixed=31|(mode?b(7):0);
        for(int i=0;i<2;i++)for(int j=2;j<9;j++)if(ask&bb(id(i,j))){
            ask^=bb(id(i,j));
            if(mode&&j==2)continue;
            hits[j-2]|=b(i);
            fixed|=b(3*j-1+i);
        }
        if(mode)link(0,7);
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
    // just that contact. If slack remains, try every first
    // deletion which preserves impossibility.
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
                bool ok=critical(mark,slack-1);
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
        ++s->trial[role];
        static cosine::Test t;
        if(t.refuted(27,g,1))return;
        ++s->left[role];
        printf("left %d %d %u %d",misses,role,mark,slack);
        for(int i=0;i<=26;i++)printf(" %u",g[i]);
        puts("");
    }

    M forbid(int i)const{
        M z=0;each(g[i],[&](int j){z|=g[j];});return z;
    }
    // Mode 2 with active x. All k private horizontals must have
    // contact degree one, with one contact between two of them.
    void add(M mark,M open,bool pair){
        if(pair&&pop(mark)>=4)test(pop(mark),mark,0);
        if(pop(mark)>=5)return;
        for(M t=open;t;t&=t-1){
            int i=fst(t);bool more=g[i]&mark;
            if(pair&&more)continue;
            add(mark|b(i),(t&(t-1))&~forbid(i),pair||more);
        }
    }
    void finish(int slack){
        ++s->full;
        if(!anchors){
            M low=0;
            for(int i=1;i<26;i++){
                int k=pop(g[i]);if(k<3)return;
                if(k==3)low|=b(i);
            }
            ++s->slots;
            add(0,low,false);
        }else{
            for(int i=1;i<26;i++)if(!(bare&b(i))&&
                                     !(g[i]&active&~row[fst(occ[i])]))return;
            ++s->slots;
            test(pop(anchors),anchors,slack);
        }
    }

    void visit(B left,M used,int slack,B possible){
        ++s->nodes;
        if(!left){finish(slack);return;}
        if(anchors&&!slack&&__builtin_popcountll(left)<=15&&
           __builtin_popcountll(left)%3==0&&!critical(anchors,0))return;

        M avail=0,reach[26]{};
        for(int i=0;i<26;i++)if(!(prev[i]&~used))avail|=b(i);
        // "paid" means this horizontal already has its required
        // contact to an active ray. A further one costs slack.
        M paid=0;
        each(anchors&~1u,[&](int i){if(g[i]&active&~row[fst(occ[i])])paid|=b(i);});
        if(!slack)avail&=~paid;
        avail&=~bare;
        int sx[9]{},sy[9]{},q=10,e=-1;
        for(B req=left;req;req&=req-1){
            int k=__builtin_ctzll(req);
            int x[9],y[9],n=0;
            for(M t=row[a[k]]&avail;t;t&=t-1){
                int i=fst(t);
                if(!reach[i])reach[i]=block(i);
                for(M w=row[d[k]]&avail;w;w&=w-1){
                    int j=fst(w);
                    if(!(possible&match[i][j]))continue;
                    if((anchors&b(i))&&(anchors&b(j))){
                        // An edge between two horizontals can form
                        // a triangle with v, outside the nine bases.
                        if(!slack||(g[i]&b(j))||(reach[i]&g[j]&rays))continue;
                    }else if((reach[i]&b(j))||(reach[i]&g[j]))continue;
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
            M edge=b(i)|b(j);
            bool more=(edge&paid)||!(edge&active);
            B keep=possible&match[i][j];
            if(keep)visit(left^bb(e),used|edge,slack-int(more),keep);
            unlink(i,j);
        }
    }

    // The pair mask records the two horizontals whose only extra
    // is their mutual one (mode 2). It is empty in modes 0 and 1.
    void start(M mark,M pair,int slack){
        if(pair&&!(pair&1)){
            M c=pair;
            int x=fst(c);c&=c-1;
            int y=fst(c);
            if(!(ask&bb(id(fst(occ[x]),fst(occ[y])))))return;
        }
        ++s->roots;
        anchors=mark; active=rays&~mark;bare=pair;
        each(mark,[&](int i){link(i,26);});
        M placed=fixed|mark;
        for(int k=2;k<9;k++){
            M fresh=row[k]&~placed;
            each(row[k],[&](int i){prev[i]=(placed&b(i))?0:fresh&(b(i)-1);});
        }
        signs();
        if(pair&&!(pair&1)){
            M c=pair;
            int x=fst(c);c&=c-1;
            int y=fst(c);
            link(x,y);
            if(match[x][y])visit(ask^bb(id(fst(occ[x]),fst(occ[y]))),placed,slack,match[x][y]);
            unlink(x,y);
        }else visit(ask,placed,slack,~B(0));
        each(mark,[&](int i){unlink(i,26);});
    }

    // For rows meeting the X mates, the two bits identify the U,V
    // slots. A missing contact has bit 0 as a placeholder. Fix the
    // first use of each axis at 0 by swapping its two private slots.
    void indices(int j,M past){
        if(j<7){
            for(M m=0;m<4;m++){
                if(m&~(past&hits[j]))continue;
                bool ok=true;
                for(int h=0;h<j;h++){
                    if(hits[h]!=3||hits[j]!=3)continue;
                    for(int t=0;t<h;t++){
                        if(hits[t]!=3||((m^bits[h])|(m^bits[t]))==3)continue;
                        B r=bb(id(2+j,2+h))|bb(id(2+j,2+t))|bb(id(2+h,2+t));
                        if(!(r&~ask))ok=false;
                    }
                }
                if(!ok)continue;
                bits[j]=m;
                if(hits[j]&1)link(1+(m&1),5+3*j);
                if(hits[j]&2)link(3+(m>>1),6+3*j);
                indices(j+1,past|hits[j]);
                if(hits[j]&2)unlink(3+(m>>1),6+3*j);
                if(hits[j]&1)unlink(1+(m&1),5+3*j);
            }
            return;
        }
        M used=0;for(int k=0;k<7;k++)used|=bits[k];if(used!=3)return;
        if(mode==2&&misses==4&&canonical(0))start(0,0,0);
        for(M mask=1;mask<128;mask++){
            const int count=pop(mask);
            if(count>3||(mode==1&&!(mask&1)))continue;
            int price=mode==0?0:mode==1?2:1;
            int slack=35-misses-price-count-(count==1?29:count==2?27:26);
            if(slack<0)continue;
            M mark=1;int old=-1,ready=0;bool ok=true;
            for(int k=0;k<7;k++)if(mask&b(k)){
                mark|=b(7+3*k);
                if(hits[k]!=3)continue;
                if(old>=0){
                    if(bits[k]!=bits[old])ok=false;
                    if(mode!=2&&!slack&&(ask&bb(id(2+k,2+old))))ok=false;
                }
                old=k;++ready;
            }
            if(!ok||ready>2||!canonical(mask))continue;
            if(mode!=2)start(mark,0,slack);
            else if(mask&1)start(mark,1|b(7),slack);
            else for(M t=mark&~1u;t;t&=t-1)for(M w=t&(t-1);w;w&=w-1)
                start(mark,b(fst(t))|b(fst(w)),slack);
        }
    }

    // Compare the index-and-mark sequence after permuting the
    // singleton rows, swapping X bases when allowed, and resetting
    // the first appearance of each index to 0.
    bool canonical(M mask)const{
        for(int h=0;h<ng;h++){
            M prior=0,swap=0;
            for(int i=0;i<7;i++){
                int k=sym[h][i+1];
                M m=bits[k];
                if(sym[h][0])m=(m>>1)|((m&1)<<1);
                swap|=m&~prior;
                prior|=hits[i];
                M a=(m^(swap&hits[i]))*2+((mask>>k)&1);
                M c=bits[i]*2+((mask>>i)&1);
                if(a<c)return false;
                if(a>c)break;
            }
        }
        return true;
    }
};

int main(){
    Stats stats[6]{};
    for(;;){
        Layout f{};
        if(!f.read())break;
        int idx=f.mode==0?0:f.mode==1?3:4;
        f.s=&stats[idx+f.misses-4];++f.s->forms;
        f.indices(0,0);
    }
    int status=0;
    for(int k=0;k<6;k++)if(stats[k].forms){
        stats[k].report(k<3?0:k==3?1:2,k<3?k+4:k==3?4:k);
        for(auto n:stats[k].left)if(n)status=1;
    }
    printf("%.3f CPU seconds\n",double(clock())/CLOCKS_PER_SEC);
    return status;
}
