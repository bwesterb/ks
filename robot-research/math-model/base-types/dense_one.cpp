#include "dense_signs.hpp"
// 056bp21. Read miss sets and symmetries from open_repeat.py.
// Vertices 0=x, 1,2=U, 3,4=V. Singleton rows occupy 5 through 25.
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
    long long forms=0,roots=0,nodes=0,full=0;
    void report(int mode,int j)const{
        printf("%d %d %lld %lld %lld %lld\n",mode,j,forms,roots,nodes,full);
    }
};

struct Layout{
    int mode,misses;
    Stats *s;
    M g[26]{},row[9]{},occ[26]{},prev[26]{};
    B ask=0;
    int a[36],d[36];
    M hits[7]{},bits[7]{},fixed=0;
    int sym[10080][8],ng=0;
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

    Signs parity; M base[26];
    void link(int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void unlink(int i,int j){g[i]^=b(j);g[j]^=b(i);}
    M block(int x)const{
        M z=g[x];each(g[x],[&](int i){z|=g[i];});return z;
    }
    bool read(){
        if(scanf("%d%d",&mode,&misses)!=2)return false;
        assert((mode==0&&4<=misses&&misses<=5)||(mode==1&&misses==4));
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
        // Mode 0 has no extra at x. In mode 1, the
        // extra at x ends in slot 7 of the first singleton Z.
        fixed=31|(mode?b(7):0);
        for(int i=0;i<2;i++)for(int j=2;j<9;j++)if(ask&bb(id(i,j))){
            ask^=bb(id(i,j));
            if(mode&&j==2)continue;
            hits[j-2]|=b(i);
            fixed|=b(3*j-1+i);
        }
        copy_n(g,26,base);
        assert(parity.init(26,occ,base,row,g));
        if(mode){link(0,7);assert(parity.insert(0,7));}
        return true;
    }

    void finish(){
        ++s->full;
        printf("left %d %d",mode,misses);
        for(int i=0;i<26;i++)printf(" %u",g[i]);
        puts("");
    }

    void visit(B left,M used,B possible){
        ++s->nodes;
        if(!left){finish();return;}
        M avail=0,reach[26]{};
        for(int i=0;i<26;i++)if(!(prev[i]&~used))avail|=b(i);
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
            int save=parity.pos;
            if(parity.insert(i,j))visit(left^bb(e),used|b(i)|b(j),possible&match[i][j]);
            parity.back(save);
            unlink(i,j);
        }
    }

    void start(){
        ++s->roots;
        for(int k=2;k<9;k++){
            M fresh=row[k]&~fixed;
            each(row[k],[&](int i){prev[i]=(fixed&b(i))?0:fresh&(b(i)-1);});
        }
        signs();
        visit(ask,fixed,~B(0));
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
                int save=parity.pos;
                if((!(hits[j]&1)||parity.insert(1+(m&1),5+3*j))&&
                   (!(hits[j]&2)||parity.insert(3+(m>>1),6+3*j)))indices(j+1,past|hits[j]);
                parity.back(save);
                if(hits[j]&2)unlink(3+(m>>1),6+3*j);
                if(hits[j]&1)unlink(1+(m&1),5+3*j);
            }
            return;
        }
        M used=0;for(int k=0;k<7;k++)used|=bits[k];if(used!=3)return;
        if(canonical())start();
    }

    // Compare the index sequence after permuting the
    // singleton rows, swapping X bases when allowed, and resetting
    // the first appearance of each index to 0.
    bool canonical()const{
        for(int h=0;h<ng;h++){
            M prior=0,swap=0;
            for(int i=0;i<7;i++){
                int k=sym[h][i+1];
                M m=bits[k];
                if(sym[h][0])m=(m>>1)|((m&1)<<1);
                swap|=m&~prior;
                prior|=hits[i];
                M a=m^(swap&hits[i]);
                M c=bits[i];
                if(a<c)return false;
                if(a>c)break;
            }
        }
        return true;
    }
};

int main(){
    Stats stats[3]{};
    for(;;){
        Layout f{};
        if(!f.read())break;
        int idx=f.mode?2:f.misses-4;
        f.s=&stats[idx];++f.s->forms;
        f.indices(0,0);
    }
    for(int k=0;k<3;k++)stats[k].report(k==2,4+(k==1));
    printf("%.3f CPU seconds\n",double(clock())/CLOCKS_PER_SEC);
}
