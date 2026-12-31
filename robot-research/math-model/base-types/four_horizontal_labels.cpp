// 056by13. Remove four coplanar labels of multiplicities 2,2,1,1.
// Each group gets four leaf indices. A single pair uses only the first
// two. Each real leaf gets two demand bits, one for each side.
// A Row is a pattern of hits to these leaves from a three-slot frame.
// Work combines three such rows over a fixed diagram of cross contacts.
// Audit enumerates contacts between the rows, then tests geometry.
// See the note for the proofs of each necessary test and output counts.
#include "../squared_intervals.hpp"
#include <string>
#include <algorithm>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
using namespace std;
using M=unsigned;
using S=uint64_t;
using Trio=array<M,3>;
using Adj=array<M,16>;
constexpr M b(int i){return 1u<<i;}
inline S sb(int i){return S(1)<<i;}
inline int fst(M x){return __builtin_ctz(x);}
inline int pop(M x){return __builtin_popcount(x);}
inline int first(S x){return __builtin_ctzll(x);}
inline int cnt(S x){return __builtin_popcountll(x);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
S chosen[16];
int other,form=0,axis[4],U[6],V[6],ob[6];
bool single(int g){return g&&g!=other;}
M omitted,dead,all;
M demand(int i,int s){return b(2*i+s);}
using Perm=array<int,16>;
vector<Perm> sym;
int key(int d,int f){return 8*d+f;}
bool configure(int d,int f){
    other=d;form=f;
    omitted=dead=0;
    for(int g=0;g<4;g++){
        axis[g]=g+(g&&((f>>(g-1))&1)?4:0);
        if(single(g))omitted|=3u<<(g*4+2),dead|=15u<<(g*8+4);
    }
    all=~dead;
    sym.clear();
    for(int x:{0,d})for(int sign:{-1,1})for(int shift:{0,8}){
        int nextd=0,nextf=0;
        Perm perm{};
        for(int g=0;g<4;g++){
            int t=(sign*(axis[g]-axis[x])+16+shift)%16;
            int k=t%4;
            if(!single(g)&&k)nextd=k;
            if(t&4){assert(k);nextf|=b(k-1);}
            for(int j=0;j<4;j++)perm[4*g+j]=4*k+(j^((t&8)?(single(g)?1:3):0));
        }
        if(key(nextd,nextf)<key(d,f))return false;
        if(key(nextd,nextf)==key(d,f))sym.push_back(perm);
    }
    int w=0;
    for(int j=1;j<4;j++)for(int i=0;i<j;i++){
        int g=i,h=j;
        if(axis[g]>axis[h])swap(g,h);
        U[w]=g;V[w]=h;ob[w++]=axis[h]-axis[g]>4;
    }
    fill_n(chosen,16,0);
    for(int i=0,p=0;i<16;i+=2)if(!(omitted&b(i))){
        for(int k=0;k<64;k++)chosen[i+((k>>p)&1)]|=sb(k);
        ++p;
    }
    return true;
}
namespace order {
static constexpr int STAR=2;
#include "four_pair_orders.hpp"
}
using Tables=__uint128_t;
Tables negative[2][4][4];
Tables roworders[2][81*81*81],crossorders[2][1<<16];
int signature(Trio codes){
    sort(codes.begin(),codes.end());return codes[0]+81*(codes[1]+81*codes[2]);
}
int subcode(int leaf,int side,bool right,int form){
    if(right&&form)leaf=3-leaf;
    if(right||form)side^=1;
    return 1+(leaf/2+(leaf%2?0:6)+(side?0:4))%8;
}
void tables(int form){
    fill_n(roworders[form],81*81*81,0);fill_n(crossorders[form],1<<16,0);
    map<int,array<int,4>> keys;
    for(int a=0;a<18;a++)for(int d=a+1;d<=18;d++)
    for(int c=0;c<18;c++)for(int e=c+1;e<=18;e++)if(!min(a,c)){
        int key=0;
        for(int i:{a,d})for(int j:{c,e}){
            int x=i-j;
            key=key*5+(x>5?4:x==5?3:x> -5?2:x== -5?1:0);
        }
        keys[key]={a,d,c,e};
    }
    assert(keys.size()<=128);
    int serial=0;
    for(auto& [key,exponents]:keys){
        order::Stars f{};f.initialise(exponents);f.generate();
        Tables mark=Tables(1)<<serial++;
        for(int l=0;l<4;l++)for(int m=0;m<4;m++){
            int r=form?3-m:m;
            int x=exponents[1-l/2]-exponents[3-r/2];
            if((l%2==0&&r%2==1&&x< -5)||(l%2==1&&r%2==0&&x>5))negative[form][l][m]|=mark;
        }
        M cross=0;
        for(int i=0;i<4;i++)each(f.extra[i],[&](int j){cross|=b(4*(i^2)+((j-4)^(form?1:2)));});
        crossorders[form][cross]|=mark;
        for(const auto& r:f.rows){
            Trio codes{};
            for(int t=0;t<3;t++)codes[t]=1+r.code[t][0]+9*(1+r.code[t][1]);
            roworders[form][signature(codes)]|=mark;
        }
    }
}
struct Row{
    Tables subset[6]{};
    Trio detail{},hit{},cells{};
    M side=0,used=0;
    int cost=0,ori=0;
    unsigned char possible[64]{};
    S alive[3]{},ok=0,few=0,full=0;
    bool build(Trio tags){
        detail=tags;
        for(int w=0;w<6;w++){
            int u=U[w],v=V[w],form=ob[w];
            Trio codes{};
            for(int t=0;t<3;t++)each(tags[t],[&](int a){
                int g=a/8,l=a/2%4,side=a%2;
                if(g==u)codes[t]+=subcode(l,side,false,form);
                if(g==v)codes[t]+=9*subcode(l,side,true,form);
            });
            subset[w]=roworders[form][signature(codes)];
            if(!subset[w])return false;
        }
        M tmp[3]{};
        for(int p=0;p<3;p++){
            tmp[p]=b(16)-1;
            alive[p]=~S(0);side|=tags[p];
            each(tags[p],[&](int a){
                int l=a/2,s=a%2,g=l/4;
                int q=l%2?(s?0:3):(s?1:2);
                M mask=0; for(int k=0;k<4;k++)mask|=b((axis[g]+4*q+k)%16);
                tmp[p]&=mask;hit[p]|=b(l);used|=b(l);alive[p]&=~chosen[l];
                ++cost;
            });
            if(!tmp[p])return false;
        }
        each(tmp[0],[&](int i){each(tmp[1],[&](int j){each(tmp[2],[&](int k){
            auto far=[](int a,int d){return abs(a-d)>=4&&abs(a-d)<=12;};
            if(far(i,j)&&far(i,k)&&far(j,k)){
                cells[0]|=b(i),cells[1]|=b(j),cells[2]|=b(k);
                int d=(16+j-i)%16;
                ori|=d<8?1:d>8?2:3;
            }
        });});});
        if(!cells[0])return false;
        for(int i=0;i<3;i++)for(S t=alive[i];t;t&=t-1)possible[first(t)]|=b(i);
        ok=alive[0]|alive[1]|alive[2];
        few=~((alive[0]&alive[1])|(alive[0]&alive[2])|(alive[1]&alive[2]));
        full=alive[0]&alive[1]&alive[2];
        return true;
    }
};
vector<Row> pool;
void rowgen(){
    vector<Trio> list;
    list.push_back({});
    for(int p=0;p<3;p++)for(int l=0;l<4;l++)for(int s=0;s<2;s++){
        Trio u{};u[p]=demand(l,s);list.push_back(u);
        if(l>=2)continue;
        for(int q=0;q<3;q++)if(q!=p)for(int m=2;m<4;m++)for(int t=0;t<2;t++){
            auto rank=[](int l,int s){return (l/2+(l%2?0:6)+(s?0:4))%8;};
            int d=abs(rank(l,s)-rank(m,t));
            if(d==3||d==5){Trio v=u;v[q]=demand(m,t);list.push_back(v);}
        }
    }
    pool.clear();
    auto generate=[&](auto&& self,int g,Trio tags)->void{
        if(g==4){
            if(!is_sorted(tags.begin(),tags.end()))return;
            Row r;if(r.build(tags)){assert(!(r.used&omitted));pool.push_back(r);}
            return;
        }
        for(const auto& add:list){
            if(single(g)&&((add[0]|add[1]|add[2])&240))continue;
            Trio extended=tags;
            for(int j=0;j<3;j++)extended[j]|=add[j]<<(8*g);
            self(self,g+1,extended);
        }
    };
    generate(generate,0,{});
    stable_sort(pool.begin(),pool.end(),[](auto&a,auto&d){return a.cost>d.cost;});
    fprintf(stderr,"form %d rows %zu\n",form,pool.size());
}
vector<M> crosses(int form){
    set<M> table;
    for(int a=0;a<18;a++)for(int d=a+1;d<=18;d++)
    for(int c=0;c<18;c++)for(int e=c+1;e<=18;e++)if(!min(a,c)){
        int x[]={a,d},y[]={c,e};M t=0;
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)if(abs(x[i]-y[j])==5){
            int l=2*i+(x[i]<y[j]),r=2*j+(x[i]>y[j]);
            if(form)r=3-r;
            t|=b(4*l+r);
        }
        table.insert(t);
    }
    assert(table.size()==20);
    return {table.begin(),table.end()};
}
struct Option{
    M t;
    Tables use;
    vector<S> rows;
};
vector<Option> options[6];
void prepare(){
    int n=pool.size();
    for(int w=0;w<6;w++){
        int u=U[w],v=V[w];
        options[w].clear();
        for(M t:crosses(ob[w])){
            bool legal=true;
            each(t,[&](int k){
                if(omitted&(b(4*u+k/4)|b(4*v+k%4)))legal=false;
            });
            if(!legal)continue;
            Tables use=crossorders[ob[w]][t];assert(use);
            vector<S> rows((n+63)/64,0);
            for(int i=0;i<n;++i)if(pool[i].subset[w]&use)rows[i/64]|=sb(i%64);
            options[w].push_back({t,use,move(rows)});
        }
    }
}
struct Stats{
    long long count=0,total=0,filtered=0,thin=0,thick=0,pairs=0,triples=0,live=0;
} stats[14];
M tuples[512]{};
struct Audit{
    struct Current{
        const Row* rows[3];
        const Adj* cross;
        const S* bad;
        S ok;
        int c,fixed,minimum;
        M certs[32];
        bool ready;
    } ctx;
    int a[27]{},d[27]{},p[27]{};
    M covers[27]{},join[27]{},pairmask[3]{},usingSlot[9]{},edge[9][9]{};
    void prepare(){
        int e=0;
        for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){
            int t=x+3*y+9*z;
            usingSlot[x]|=b(t);usingSlot[3+y]|=b(t);usingSlot[6+z]|=b(t);
        }
        for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(i/3!=j/3){
            a[e]=i;d[e]=j;p[e]=3-i/3-j/3;pairmask[p[e]]|=b(e);
            covers[e]=usingSlot[i]&usingSlot[j];
            each(covers[e],[&](int t){join[t]|=b(e);});
            edge[i][j]=edge[j][i]=b(e);
            ++e;
        }
        assert(e==27);
    }
    long long entered=0,partial=0,complete=0,good=0,passK=0,signs=0,square=0,trial=0,deep=0,left=0;
    void clear(){
        entered=partial=complete=good=passK=signs=square=trial=deep=left=0;
        cache.clear();
    }
    void report(){
        printf(" %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
               entered,partial,complete,good,passK,signs,square,trial,deep,left);
    }
    void certificates(){
        ctx.ready=true;
        int n=0;
        for(int t=0;t<ctx.c;t++){
            M w=0;
            for(S q=ctx.bad[t];q;q&=q-1){
                int f=first(q),k=0;
                for(int j=0;j<3;j++)k|=ctx.rows[j]->possible[f]<<(3*j);
                w|=tuples[k];
            }
            ctx.certs[n++]=w;
        }
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            M hits=ctx.rows[i]->hit[j];
            each(hits,[&](int l){
                S allow=chosen[l]&ctx.ok;
                each(hits^b(l),[&](int z){allow&=~chosen[z];});
                M w=0;
                for(S q=allow;q;q&=q-1){
                    int f=first(q),k=0;
                    for(int t=0;t<3;t++)k|=(t==i?b(j):ctx.rows[t]->possible[f])<<(3*t);
                    w|=tuples[k];
                }
                ctx.certs[n++]=w;
            });
        }
        assert(n==ctx.fixed);
    }

    using G=array<M,26>;
    G g{};
    static void link(G& graph,int i,int j){graph[i]|=b(j);graph[j]|=b(i);}
    void add(int i,int j){link(g,i,j);}
    static M context(int i){return i<12?3u<<(i&~1):7u<<(i-(i-12)%3);}
    static int ind(int i){return i-pop(omitted&(b(i)-1));}
    static int unpack(int i){
        for(int l=0;l<16;l++)if(!(omitted&b(l))&&i--==0)return l;
        abort();
    }
    static int label(int i){return unpack(i)/4;}
    static int base(int i){return i<12?i/2:6+(i-12)/3;}
    static int next(int i,int step){
        if(i<12){
            int f=(step+(i%2))%3;
            return f==2?21+label(i):(i&~1)+f;
        }
        return 12+3*((i-12)/3)+(i-12+step)%3;
    }
    void make(M present){
        g.fill(0);
        for(int i=0;i<16;i++)if(!(omitted&b(i))){
            add(ind(i),ind(i^1));add(ind(i),21+i/4);
            each((*ctx.cross)[i],[&](int j){add(ind(i),ind(j));});
        }
        for(int j=0;j<4;j++)add(21+j,25);
        for(int j=0;j<3;j++)for(int i=0;i<3;i++){
            int u=12+3*j+i;
            add(u,12+3*j+(i+1)%3);each(ctx.rows[j]->hit[i],[&](int p){add(u,ind(p));});
        }
        for(M t=present;t;t&=t-1)add(12+a[fst(t)],12+d[fst(t)]);
    }
    bool frame()const{
        int K[21]{};
        M incident[21]{};
        for(int i=0;i<21;i++){
            K[i]=pop(g[i])-2+(i<12&&!single(label(i)));
            if(K[i]>6||K[i]<=0)return false;
            M z=g[i]&(b(21)-1)&~context(i);
            if(!z)return false;
            each(z,[&](int j){incident[i]|=b(base(j));});
            for(M t=z&(b(i)-1);t;t&=t-1){
                int j=fst(t);
                if(K[i]+K[j]>8||(incident[i]&incident[j]))return false;
            }
        }
        return true;
    }
    set<pair<int,G>> cache;
    // Sorting only helps to find repeated graphs. Equality of full
    // adjacency matrices after a permutation certifies isomorphism.
    G key(G g,int n){
        uint64_t state[26]{},code[26]{};
        int p[26],q[26];
        for(int i=0;i<n;++i){state[i]=1; p[i]=i;}
        for(int t=0;t<6;++t){
            for(int i=0;i<n;++i){
                code[i]=state[i]*2324237332ULL;
                for(unsigned s=g[i];s;s&=s-1)code[i]+=state[__builtin_ctz(s)];
            }
            for(int i=0;i<n;++i)state[i]=(code[i]^(code[i]>>19))*10127466632017123ULL;
        }
        sort(p,p+n,[&](int i,int j){
            int a=pop(g[i]),b=pop(g[j]);
            return a!=b?a<b:state[i]<state[j];
        });
        for(int i=0;i<n;++i)q[p[i]]=i;
        G result{};
        for(int i=0;i<n;++i)for(unsigned s=g[p[i]];s;s&=s-1)
            result[i]|=1u<<q[__builtin_ctz(s)];
        return result;
    }

    bool mergeable(M p,M q)const{
        if((p|q)>=b(21))return false;
        for(M t=p;t;t&=t-1)for(M u=q;u;u&=u-1){
            int i=fst(t),j=fst(u);if(i<12&&j<12)return false;
            for(M z=context(i);z;z&=z-1)if(g[fst(z)]&context(j))return false;
        }
        return true;
    }
    void check(const G& h,const G& pre,int n){
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            M t=h[i]&h[j];if(!(t&(t-1)))continue;
            if(n==24)return;
            auto glue=[&](int u,int v){
                if(u<v)swap(u,v);
                if(!mergeable(pre[u],pre[v]))return;
                auto pos=[&](int i){return i==u?v:i-(i>u);};
                G f{},y{};
                for(int i=0;i<n;i++){
                    y[pos(i)]|=pre[i];
                    each(h[i]&(b(i)-1),[&](int j){link(f,pos(i),pos(j));});
                }
                check(f,y,n-1);
            };
            glue(i,j);glue(fst(t),fst(t&(t-1)));return;
        }
        ++square;
        auto sample=key(h,n);
        if(!cache.emplace(n,sample).second)return;
        if(cache.size()>1000000)cache.clear();
        ++trial;
        if(trial%10000==0)fprintf(stderr,"progress %lld %lld %lld %lld %lld %lld %lld %lld %lld %.3f\n",entered,partial,complete,good,passK,square,trial,deep,left,double(clock())/CLOCKS_PER_SEC);

        static cosine::Test tst;
        if(tst.refuted(n,sample.data(),1))return;
        ++deep;
        for(int depth:{8,34,64})if(tst.refuted(n,sample.data(),depth))return;
        fprintf(stderr,"left %d",n);for(int i=0;i<n;i++)fprintf(stderr," %u",sample[i]);fprintf(stderr,"\n");
        ++left;
    }

    // Adapted from four_pair_signs.hpp.
    // Signs of the inner products of all pairs, including common X.
    // Pair signs occupy columns 0..324, frame signs 325..333.
    // Column 334 is the constant. Negative signs are encoded by one.
    struct Parity {
        using E=unsigned long long;
        static constexpr int W=6,N=26*25/2+10;
        struct Vec {
            E t[W];
            void flip(int i){t[i>>6]^=1ULL<<(i&63);}
            void xor_with(const Vec& a){for(int i=0;i<W;++i)t[i]^=a.t[i];}
            int first()const{
                for(int i=0;i<W;++i)if(t[i])return 64*i+__builtin_ctzll(t[i]);
                return -1;
            }
        };
        Vec basis[N];
        bool seen[N];
        static int idx(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
        bool add(Vec e){
            for(;;){
                int k=e.first();
                if(k<0)return true;
                if(k==N-1)return false;
                if(!seen[k]){seen[k]=true;basis[k]=e;return true;}
                e.xor_with(basis[k]);
            }
        }
        bool set(int i,int j,bool neg){
            if(i==j)return !neg;
            Vec e{};
            e.flip(idx(i,j));if(neg)e.flip(N-1);
            return add(e);
        }
        static int ori(int i){return N-10+i;}
        // F=(i,a,b), G=(j,c,d). Orthogonality, then the cofactor
        // equation of 056by7 section 1.
        bool contact(int i,int a,int b,int j,int c,int d,int left,int right){
            Vec t{};
            t.flip(idx(a,c));t.flip(idx(a,d));t.flip(idx(i,c));t.flip(idx(i,d));t.flip(N-1);
            if(!add(t))return false;
            Vec r{};
            r.flip(idx(b,c));r.flip(idx(b,d));r.flip(idx(i,c));r.flip(idx(i,d));r.flip(N-1);
            if(!add(r))return false;
            Vec s{};
            s.flip(idx(a,c));s.flip(idx(b,c));s.flip(idx(a,j));s.flip(idx(b,j));s.flip(N-1);
            if(!add(s))return false;
            Vec u{};
            u.flip(ori(left));u.flip(ori(right));u.flip(idx(i,c));u.flip(idx(a,j));u.flip(idx(b,d));u.flip(N-1);
            return add(u);
        }

        bool orientation(int b,bool neg){
            Vec t{};t.flip(ori(b));if(neg)t.flip(N-1);return add(t);
        }
        bool projected(int b,int u,int v,bool neg){
            Vec t{};t.flip(ori(b));t.flip(idx(u,v));if(neg)t.flip(N-1);return add(t);
        }
        // Rectangle from the three-edge paths across a contact.
        bool relation(int a,int c,int w,int v){
            Vec t{};
            if(w!=v)t.flip(idx(w,v));
            t.flip(idx(a,c));
            t.flip(idx(a,v));
            t.flip(idx(w,c));
            return add(t);
        }

        // Three-edge paths across a listed edge with third slot c.
        bool path(int i,int j,int c,const G& g){
            M left=g[i]&~(::b(j)|::b(c)),right=g[j]&~(::b(i)|::b(c));
            for(M a=left;a;a&=a-1)for(M b=right;b;b&=b-1){
                int p=::fst(a),q=::fst(b);
                Vec e{};
                if(p!=q)e.flip(idx(p,q));
                e.flip(idx(p,c));e.flip(idx(q,c));
                if(!add(e))return false;
            }
            return true;
        }
        bool tri(int i,int j,int k,const G& g){
            return path(i,j,k,g)&&path(i,k,j,g)&&path(j,k,i,g);
        }
    };

    Tables orderSet[6]{};
    bool sign(){
        Parity p;
        fill_n(p.seen,p.N,false);
        for(int i=0;i<21;i++)if(!p.set(i,25,false))return false;
        for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(!p.set(21+i,21+j,abs(axis[i]-axis[j])>4))return false;
        for(int i=0;i<12;i++){
            int u=label(i);
            if(!(i%2)&&!p.orientation(i/2,true))return false;
            for(int j=0;j<4;j++)if(j!=u&&!p.set(i,21+j,(axis[u]<axis[j])^(i%2)))return false;
            for(int j=0;j<i;j++){
                if(i/2==j/2)continue;
                int v=label(j);
                if(u==v){
                    if(!p.set(i,j,(i%2)==0&&(j%2)==1))return false;
                    continue;
                }
                int w=u*(u-1)/2+v;
                int x=unpack(i)%4,y=unpack(j)%4;
                if(axis[u]>axis[v])swap(x,y);
                Tables z=negative[ob[w]][x][y]&orderSet[w];
                if((!z||z==orderSet[w])&&!p.set(i,j,bool(z)))return false;
            }
        }
        for(int r=0;r<3;r++){
            int ori=ctx.rows[r]->ori;
            if(ori!=3&&!p.orientation(r+6,ori==2))return false;
            for(int k=0;k<4;k++)for(int a=0;a<3;a++){
                M hit=(ctx.rows[r]->detail[a]>>(8*k))&255;
                if(!hit)continue;
                int sa=fst(hit)%2?1:-1;
                if(!p.set(12+3*r+a,21+k,sa<0))return false;
                int d=(a+1)%3,e=(a+2)%3;
                M other=(ctx.rows[r]->detail[d]>>(8*k))&255;
                if(!other)continue;
                int sd=fst(other)%2?1:-1;
                auto rank=[](M t){
                    int l=fst(t)/2;
                    return (l/2+(l%2?0:6)+(fst(t)%2?0:4))%8;
                };
                int turn=(rank(other)-rank(hit)+8)%8;
                assert(turn==3||turn==5);
                int z=turn==3?1:-1;
                assert(abs(z)==1);
                if(!p.projected(6+r,12+3*r+e,21+k,sa*sd*z<0))return false;
            }
        }
        for(int i=0;i<21;i++)for(M s=g[i]&(b(i)-1);s;s&=s-1){
            int j=fst(s);
            if(base(i)==base(j))continue;
            if(!p.contact(i,next(i,1),next(i,2),j,next(j,1),next(j,2),base(i),base(j)))return false;
        }
        auto distinct=[&](int i,int j){
            if(i==j)return false;
            if(i>=21||j>=21)return true;
            if(i<12&&j<12)return true;
            if(base(i)==base(j))return true;
            if(i<12||j<12){
                int k=label(min(i,j));
                if(ctx.rows[(max(i,j)-12)/3]->side&(255u<<(8*k)))return true;
            }
            return !mergeable(b(i),b(j));
        };
        for(int i=0;i<21;++i)for(M s=g[i]&(b(i)-1);s;s&=s-1){
            int j=fst(s);
            if(base(i)==base(j))continue;
            int a=next(i,1),c=next(j,1);
            for(M l=g[i]&~(b(j)|b(a));l;l&=l-1){
                int w=fst(l);
                if(!distinct(w,j))continue;
                for(M r=g[j]&~(b(i)|b(c));r;r&=r-1){
                    int v=fst(r);
                    if(!distinct(v,i))continue;
                    if(!p.relation(a,c,w,v))return false;
                }
            }
        }
        for(int i=0;i<12;i+=2)if(!p.tri(i,i+1,21+label(i),g))return false;
        for(int i=12;i<21;i+=3)if(!p.tri(i,i+1,i+2,g))return false;
        M dist[26]{};
        for(int i=0;i<26;++i)for(int j=0;j<i;++j)if(distinct(i,j)){
            dist[i]|=::b(j);dist[j]|=::b(i);
        }
        // Read off signs determined by the elimination. Within each
        // frame only propagate on rays known distinct from all axes.
        M pos[26]{},neg[26]{};
        for(int i=0;i<26;++i)pos[i]=::b(i);
        for(int i=p.N-2;i>=0;--i)if(p.seen[i]){
            auto& e=p.basis[i];e.flip(i);
            for(;;){
                int j=e.first();
                if(j<0||j==p.N-1||!p.seen[j])break;
                e.xor_with(p.basis[j]);
            }
            e.flip(i);
        }
        for(int j=1;j<26;++j)for(int i=0;i<j;++i)if(!(g[j]&::b(i))){
            int d=p.idx(i,j);
            if(!p.seen[d])continue;
            auto& e=p.basis[d];e.flip(d);
            int k=e.first();
            if(k<0||k==p.N-1){
                auto q=k<0?pos:neg;q[i]|=::b(j);q[j]|=::b(i);
            }
            e.flip(d);
        }
        int steps=0;
        bool again=true;
        while(again&&++steps<=8){
            again=false;
            for(int t=0;t<9;++t){
                int a=t<6?2*t:12+3*(t-6);
                int b=next(a,1),c=next(a,2);
                M separate=dist[a]&dist[b]&dist[c];
                for(M l=separate;l;l&=l-1){
                    int i=first(l);
                    M yes=l&~::b(i),no=yes;
                    for(int d:{a,b,c}){
                        if(g[d]&::b(i))continue;
                        if(pos[d]&::b(i)){
                            yes &= pos[d]|g[d];
                            no &= neg[d]|g[d];
                        }else if(neg[d]&::b(i)){
                            yes &= neg[d]|g[d];
                            no &= pos[d]|g[d];
                        }else{
                            yes &= g[d];no &= g[d];
                        }
                    }
                    if(yes&(g[i]|neg[i]|no))return false;
                    if(no&(g[i]|pos[i]))return false;
                    yes&=~pos[i];no&=~neg[i];
                    if(yes||no){
                        again=true;
                        each(yes,[&](int j){pos[j]|=::b(i);});
                        each(no,[&](int j){neg[j]|=::b(i);});
                        pos[i]|=yes;neg[i]|=no;
                    }
                }
            }
        }
        for(int i=1;i<26;++i)for(M s=(pos[i]|neg[i])&(::b(i)-1);s;s&=s-1){
            int j=first(s);
            if(!p.set(i,j,bool(neg[i]&::b(j))))return false;
        }

        return true;
    }


    void final(M present){
        make(present);if(!frame())return;
        ++passK;
        if(!sign())return;
        ++signs;
        G pre{};for(int i=0;i<26;i++)pre[i]=b(i);
        check(g,pre,26);
    }
    M witnesses[4]{};
    void visit(M live,M free,M choice,M present,M need,int n){
        ++partial;
        if(!live){
            if(need||n<ctx.minimum)return;
            ++complete;
            if(!ctx.ready)certificates();
            for(int i=0;i<ctx.fixed;i++)if(!(ctx.certs[i]&free))return;
            ++good;final(present);
            return;
        }
        if(!choice)return;
        M ask=0;int least=4;
        for(M t=live;t;t&=t-1){
            M m=choice&join[fst(t)];
            if(!m)return;
            int k=pop(m);if(k<least)ask=m,least=k;
        }
        for(;ask;ask&=ask-1){
            int e=fst(ask);choice&=~b(e);
            bool safe=true;
            M old[3];int t=n-ctx.fixed;
            for(int j=0;j<t;j++){
                old[j]=witnesses[j];
                if(!(witnesses[j]&=~covers[e]))safe=false;
            }
            witnesses[t]=live&covers[e];
            if(safe)visit(live&~covers[e],free&~covers[e],choice&~pairmask[p[e]],present|b(e),need&~(b(a[e])|b(d[e])),n+1);
            for(int j=0;j<t;j++)witnesses[j]=old[j];
        }
    }
    void run(const Adj& edges,S ok,const S*bad,int c,int minimum,const Row& r1,const Row& r2,const Row& r3,Tables* mem,M live){
        ++entered;
        ctx.c=c;ctx.fixed=c;ctx.minimum=minimum;ctx.bad=bad;ctx.cross=&edges;
        ctx.ok=ok;ctx.ready=false;
        ctx.rows[0]=&r1;ctx.rows[1]=&r2;ctx.rows[2]=&r3;
        copy_n(mem,6,orderSet);
        M need=0;
        for(int i=0;i<3;i++){
            ctx.fixed+=ctx.rows[i]->cost;
            for(int j=0;j<3;j++)if(!ctx.rows[i]->hit[j])need|=b(3*i+j);
        }
        visit(live,b(27)-1,b(27)-1,0,need,ctx.fixed);
    }
} audit;

struct Work{
    const Option* o[6];
    Adj g{},cross{};
    M side=0;
    S ok=~S(0),bad[12]{};
    int c=0;
    bool build(){
        for(int w=0;w<6;w++)each(o[w]->t,[&](int k){
            int a=4*U[w]+k/4,d=4*V[w]+k%4;
            cross[a]|=b(d);cross[d]|=b(a);
            side|=demand(a,d%2==0)|demand(d,a%2==1);
            bad[c]=chosen[a]&chosen[d];ok&=~bad[c];++c;
        });
        if(c<2||pop(side)<4)return false;
        for(auto& perm:sym){
            Adj h{};
            for(int i=0;i<16;i++)each(cross[i],[&](int j){h[perm[i]]|=b(perm[j]);});
            if(h<cross)return false;
        }
        for(int i=0;i<16;i++)g[i]=cross[i]|b(i^1);
        for(int i=0;i<16;i++)for(int j=0;j<i;j++){
            M t=g[i]&g[j];if(pop(t)>1||(t&&(g[i]&b(j))))return false;
        }
        S orig[12]{};copy(bad,bad+c,orig);
        for(int i=0;i<c;i++){
            for(int j=0;j<c;j++)if(i!=j)bad[i]&=~orig[j];
            if(!bad[i])return false;
        }
        return true;
    }
    bool allowed(const Row&r)const{
        for(int i=0;i<c;i++)if(!(r.ok&bad[i]))return false;
        for(M mask:r.hit)for(M s=mask;s;s&=s-1){
            int i=fst(s);
            S possible=chosen[i]&ok;
            for(M t=mask^b(i);t;t&=t-1)possible&=~chosen[fst(t)];
            if(!possible)return false;
        }
        return true;
    }
    // Every contact between actual leaves strictly increases the
    // height from the first leaf to the mate of the second.
    bool heights()const{
        Adj out{};
        for(int i=0;i<16;i++)each(cross[i],[&](int j){out[i]|=b(j^1);});
        for(int h=0;h<4;h++)if(!single(h)){
            int p=4*h;
            out[p+2]|=b(p);out[p+1]|=b(p+3);
        }
        for(int p=0;p<16;p++)for(int i=0;i<16;i++)if(out[i]&b(p))out[i]|=out[p];
        for(int i=0;i<16;i++)if(out[i]&b(i))return false;
        return true;
    }
    struct Entry{
        int index,cost,gain;
        M side;
        S few,live,full,h[6];
    };
    vector<Entry> ents;
    int arrayid[3]{};
    bool witnesses(int a,int d,int j)const{
        int ids[]={a,d,j};
        S common=~S(0);for(int i:ids)common&=ents[i].live;
        for(int i=0;i<c;i++)if(!(common&bad[i]))return false;
        for(int i=0;i<3;i++){
            S allow=ok&ents[ids[(i+1)%3]].live&ents[ids[(i+2)%3]].live;
            auto& e=ents[ids[i]];
            for(int t=0;t<e.cost;t++)if(!(e.h[t]&allow))return false;
        }
        return true;
    }
    static M repairs(M absent){return (absent|(absent>>2))&0x33333333u;}
    int need(M absent)const{
        M marks=repairs(absent);
        bool costly=false;
        int n=pop(marks),solo=0;
        for(int i=0;i<4;i++)if(single(i))solo+=pop((marks>>(8*i))&255);
        if(n==0)return 3;
        if(n==1)return solo?17:14;
        if(solo>=2)return 32;
        if(((marks>>4)&marks)&0x03030303u)costly=true;
        return solo||costly?29:27;
    }
    void test(int i,int j,int k,int limit,Tables* mem){
        auto& st=stats[c];
        ++st.filtered;
        auto& a=pool[ents[i].index];auto& r=pool[ents[j].index];auto& d=pool[ents[k].index];
        M live=0;
        S allowed=ok&a.ok&r.ok&d.ok;
        for(S t=allowed;t;t&=t-1){
            int h=first(t);
            live|=tuples[a.possible[h]+8*r.possible[h]+64*d.possible[h]];
        }
        if(pop(live)>9)return;
        ++st.live;
        audit.run(cross,ok,bad,c,limit,a,r,d,mem,live);
    }
    void combine(bool thick){
        int n=ents.size();if(!n)return;
        auto& st=stats[c];
        // At most eighteen further hits are available.
        int target=thick?24-c:22-pop(side);
        if(target>18)return;
        for(auto& e:ents)e.gain=thick?e.cost:pop(e.side&~side);
        sort(ents.begin(),ents.end(),[](auto& a,auto& d){return a.gain>d.gain;});
        if(3*ents.front().gain<target)return;
        static vector<int> cover[32],few[64],empty[64];
        for(auto& v:cover)v.clear();
        for(auto& v:few)v.clear();
        for(auto& v:empty)v.clear();
        int cap=0;
        while(cap<n&&ents[cap].gain>=target-12)cap++;
        if(thick)st.thick+=cap;else st.thin+=cap;
        for(int i=0;i<cap;i++){
            auto& e=ents[i];
            if(!thick)each(e.side&~side,[&](int t){cover[t].push_back(i);});
            for(S q=ok&e.few;q;q&=q-1)few[first(q)].push_back(i);
            for(S q=ok&~e.live;q;q&=q-1)empty[first(q)].push_back(i);
        }
        for(int i=0;i<cap&&3*ents[i].gain>=target;i++){
            auto& a=ents[i];auto& r=pool[a.index];
            int rest=target-a.gain;
            M have=side|a.side;
            for(int j=i;j<cap&&2*ents[j].gain>=rest;j++){
                auto& d=ents[j];auto& s=pool[d.index];
                int limit=thick?rest-d.gain:22-pop(have|d.side);
                if(d.gain<limit)continue;
                M deficit=all&~(have|d.side);
                if(thick&&pop(deficit)>10)continue;
                S poss=a.live&d.live;
                bool allow=true;
                for(int w=0;w<c;w++)if(!(poss&bad[w]))allow=false;
                if(!allow)continue;
                Tables common[6];
                for(int w=0;w<6;w++)if(!(common[w]=o[w]->use&r.subset[w]&s.subset[w])){allow=false;break;}
                if(!allow)continue;
                ++st.pairs;
                S live=ok&poss;
                S mustSome=live&~(a.few&d.few);
                S both=live&~(a.few|d.few);
                S mustEmpty=both&(a.full|d.full);
                S mustFew=both|(live&(a.full|d.full));
                auto tryrow=[&](int k){
                    auto& e=ents[k];
                    if((mustEmpty&e.live)||(mustFew&~e.few)||(mustSome&e.full))return;
                    M left=deficit&~e.side;
                    if(((left>>1)&left&0x55555555u)||(pop(repairs(left))>=2)!=thick)return;
                    int bound=need(left),hits=c+a.cost+d.cost+e.cost;
                    if(hits+3<bound)return;
                    Tables mem[6];auto& t=pool[e.index];
                    for(int w=0;w<6;w++)if(!(mem[w]=common[w]&t.subset[w]))return;
                    ++st.triples;
                    if(!witnesses(i,j,k))return;
                    test(i,j,k,bound,mem);
                };
                const vector<int>* best=nullptr;
                size_t len=cap;
                for(S t=mustEmpty;t;t&=t-1){
                    int q=first(t);if(empty[q].size()<len)best=&empty[q],len=best->size();
                }
                for(S t=mustFew;t;t&=t-1){
                    int q=first(t);if(few[q].size()<len)best=&few[q],len=best->size();
                }
                if(len==0)continue;
                auto scan=[&](const vector<int>& v,M avoid=0){
                    for(auto it=lower_bound(v.begin(),v.end(),j);it!=v.end();++it){
                        if(ents[*it].gain<limit)break;
                        if(!(ents[*it].side&avoid))tryrow(*it);
                    }
                };
                if(!thick&&pop(repairs(deficit))>=2){
                    int p=fst(deficit);
                    each(deficit,[&](int x){if(cover[x].size()<cover[p].size())p=x;});
                    M z=deficit&~(b(p)|b(p^2));int q=fst(z);
                    each(z,[&](int x){if(cover[x].size()<cover[q].size())q=x;});
                    if(cover[p].size()+cover[q].size()<len){
                        scan(cover[p]);scan(cover[q],b(p));continue;
                    }
                }
                if(best)scan(*best);
                else for(int k=j;k<cap&&ents[k].gain>=limit;k++)tryrow(k);
            }
        }
    }
    void run(){
        if(!build()||!heights())return;
        auto& st=stats[c];++st.count;
        M total=side;S poss=0;
        int n=(pool.size()+63)/64;
        for(int i=0;i<n;i++){
            S v=(o[0]->rows[i]&o[1]->rows[i])&(o[2]->rows[i]&o[3]->rows[i])&(o[4]->rows[i]&o[5]->rows[i]);
            st.total+=cnt(v);
            for(;v;v&=v-1){
                int j=i*64+first(v);
                const Row& r=pool[j];
                if(pop(r.side|side)<10&&(c<6||r.cost<12-c))continue;
                if(!allowed(r))continue;
                total|=r.side;poss|=r.few;
                Entry e{j,r.cost,0,r.side,r.few,r.ok,r.full,{}};
                int h=0;
                for(M q:r.hit)for(M w=q;w;w&=w-1){
                    int l=fst(w);S u=chosen[l]&ok;
                    for(M z=q^b(l);z;z&=z-1)u&=~chosen[fst(z)];
                    e.h[h++]=u;
                }
                ents.push_back(e);
            }
        }
        if(pop(total)<20||(ok&~poss))return;
        if(pop(total)>=22)combine(false);
        if(c>=6)combine(true);
    }
};
int main(int argc,char**argv){
    for(int k=0;k<512;k++)for(int a=0;a<27;a++){
        M m=b(a%3)|b(3+a/3%3)|b(6+a/9);
        if((k&m)==m)tuples[k]|=b(a);
    }
    audit.prepare();tables(0);tables(1);
    for(int g=1;g<4;g++)for(int k=0;k<8;k++)if(configure(g,k)&&(argc<2||atoi(argv[1])==key(g,k))){
        rowgen();prepare();audit.clear();
        fill_n(stats,14,Stats{});
        Work w{};
        auto go=[&](auto&& self,int t)->void{
            if(t==6){Work a=w;a.run();return;}
            for(const auto& o:options[t]){w.o[t]=&o;self(self,t+1);}
        };
        go(go,0);
        printf("key %d %d %zu %zu %.3f\n",g,k,sym.size(),pool.size(),double(clock())/CLOCKS_PER_SEC);
        for(int i=0;i<=12;i++)if(stats[i].count){
            auto& s=stats[i];printf("  %d %lld %lld %lld %lld %lld %lld %lld %lld\n",i,s.count,s.total,s.thin,s.thick,s.pairs,s.triples,s.filtered,s.live);
        }
        audit.report();fflush(stdout);
    }
}
