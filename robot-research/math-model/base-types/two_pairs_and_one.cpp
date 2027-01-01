// 056by12. Three coplanar marks occurring twice, twice and once.
// A leaf index is 4*group + 2*pair + sign, with 0 for positive.
// The lone pair has an unused companion at index 1 in its group.
// Two bits per leaf describe the directed demands. The bit numbered
// by an assignment in 0..63 records its validity, and the unused
// companion doubles the 32 actual assignments.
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
using Adj=array<M,12>;
constexpr M b(int i){return 1u<<i;}
inline S sb(int i){return S(1)<<i;}
inline int fst(M x){return __builtin_ctz(x);}
inline int pop(M x){return __builtin_popcount(x);}
inline int first(S x){return __builtin_ctzll(x);}
inline int cnt(S x){return __builtin_popcountll(x);}
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
S chosen[12];
int form,single;M omitted,dead;
int axis(int g){return g*(1+3*form);}
int dir(int g,int h){int d=(axis(h)-axis(g)+12)%12;assert(d&&d!=6);return d<6?1:-1;}
M demand(int i,int s){return b(2*i+s);}
M all;
namespace order {
static constexpr int STAR=2;
#include "four_pair_orders.hpp"
}
using Tables=__uint128_t;
Tables negative[4][4];
Tables roworders[81*81*81],crossorders[1<<16];
int signature(Trio codes){
    sort(codes.begin(),codes.end());return codes[0]+81*(codes[1]+81*codes[2]);
}
int subcode(int leaf,int side,bool right){
    if(right&&form)leaf=3-leaf;
    if(right||form)side^=1;
    return 1+(leaf/2+(leaf%2?0:6)+(side?0:4))%8;
}
void tables(){
    for(auto& row:negative)fill_n(row,4,0);
    fill_n(roworders,81*81*81,0);fill_n(crossorders,1<<16,0);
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
            if((l%2==0&&r%2==1&&x< -5)||(l%2==1&&r%2==0&&x>5))negative[l][m]|=mark;
        }
        M cross=0;
        for(int i=0;i<4;i++)each(f.extra[i],[&](int j){cross|=b(4*(i^2)+((j-4)^(form?1:2)));});
        crossorders[cross]|=mark;
        for(const auto& r:f.rows){
            Trio codes{};
            for(int t=0;t<3;t++)codes[t]=1+r.code[t][0]+9*(1+r.code[t][1]);
            roworders[signature(codes)]|=mark;
        }
    }
}
struct Row{
    Tables subset[3]{};
    Trio detail{},hit{},cells{};
    M side=0,used=0;
    int cost=0;
    unsigned char possible[64]{};
    S alive[3]{},ok=0,few=0,full=0;
    bool build(Trio tags){
        detail=tags;
        for(int w=0;w<3;w++){
            int u=w==2&&!form?0:w,v=w==2&&!form?2:(w+1)%3;
            Trio codes{};
            for(int t=0;t<3;t++)each(tags[t],[&](int a){
                int g=a/8,l=a/2%4,side=a%2;
                if(g==u)codes[t]+=subcode(l,side,false);
                if(g==v)codes[t]+=9*subcode(l,side,true);
            });
            subset[w]=roworders[signature(codes)];
            if(!subset[w])return false;
        }
        M tmp[3]{};
        for(int p=0;p<3;p++){
            tmp[p]=b(12)-1;
            alive[p]=~S(0);side|=tags[p];
            each(tags[p],[&](int a){
                int l=a/2,s=a%2,g=l/4;
                int q=l%2?(s?0:3):(s?1:2);
                M mask=0; for(int k=0;k<3;k++)mask|=b((axis(g)+3*q+k)%12);
                tmp[p]&=mask;hit[p]|=b(l);used|=b(l);alive[p]&=~chosen[l];
                ++cost;
            });
            if(!tmp[p])return false;
        }
        each(tmp[0],[&](int i){each(tmp[1],[&](int j){each(tmp[2],[&](int k){
            auto far=[](int a,int d){return abs(a-d)>=3&&abs(a-d)<=9;};
            if(far(i,j)&&far(i,k)&&far(j,k))cells[0]|=b(i),cells[1]|=b(j),cells[2]|=b(k);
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
    for(auto a:list)for(auto d:list)for(auto e:list){
        Trio tags{};
        for(int i=0;i<3;i++)tags[i]=a[i]|(d[i]<<8)|(e[i]<<16);
        if(!is_sorted(tags.begin(),tags.end()))continue;
        Row r;if(r.build(tags)&&!(r.used&omitted))pool.push_back(r);
    }
    stable_sort(pool.begin(),pool.end(),[](auto&a,auto&d){return a.cost>d.cost;});
    fprintf(stderr,"form %d rows %zu\n",form,pool.size());
}
vector<M> crosses(){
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
// Full-row contacts, sign propagation and squared-cosine tests.
struct Audit {
    using U=__uint128_t;
    static U bit(int i){return U(1)<<i;}
    static int low(U x){return S(x)?first(S(x)):64+first(S(x>>64));}
    static constexpr int N=3000;
    uint16_t compatible[N][N];
    array<int,3> ranks[N][3];
    M columns[N][3][3];
    using Cells=array<int,3>;
    vector<Cells> triples;
    vector<vector<int>> domains;
    int which[N]{},forced[N]{};
    M joins[256][256];
    uint16_t compatibleCells[3000][3000];
    static int det(int a,int b,int n){
        if(a==-1||b==-1)return 2;
        int d=(b-a+8*n)%(8*n);
        if(d==0||d==4*n)return (a&1)?2:0;
        return d<4*n?1:-1;
    }
    static bool apart(int a,int b,int n){
        if(a==-1||b==-1)return true;
        int d=abs(a-b);
        return min(d,8*n-d)+(a&b&1)>2*n;
    }
    static bool test_sign(int a,int b,int c,int d,int n,int x,int y){
        int l=det(a,b,n),r=det(c,d,n);
        if(!l||!r)return false;
        return l==2 || r==2 || l==r || apart(x,y,n);
    }
    static bool valid_edge(const array<int,3>& a,int i,const array<int,3>& b,int j,int n){
        if(!apart(a[i],b[j],n))return false;
        for(int p=0;p<3;++p)if(p!=i){
            // [a_p,b_j] = D_(p',j)[a_p,a_p']
            int t=3-p-i;
            if(!test_sign(a[p],b[j],a[p],a[t],n,a[t],b[j]))return false;
            for(int q=0;q<3;++q)if(q!=j){
                if(!test_sign(a[p],b[j],a[i],b[q],n,a[p],b[q]))return false;
            }
        }
        for(int q=0;q<3;++q)if(q!=j){
            int t=3-q-j;
            if(!test_sign(a[i],b[q],b[t],b[q],n,a[i],b[t]))return false;
        }
        return true;
    }

    // Distinct row domains in the order of twelve azimuth cells.
    // Open cell k is coded by 2*k+1 when testing determinant signs.
    void cellgroups(){
        int n=pool.size();
        triples.clear();domains.clear();
        for(int x=0;x<12;x++)for(int y=0;y<12;y++)for(int z=0;z<12;z++){
            auto far=[](int x,int y){return abs(x-y)>=3&&abs(x-y)<=9;};
            if(far(x,y)&&far(y,z)&&far(z,x))triples.push_back({2*x+1,2*y+1,2*z+1});
        }
        int h=triples.size();assert(h<=256);
        for(int i=0;i<h;i++)for(int j=0;j<h;j++){
            M t=0;
            for(int p=0;p<3;p++)for(int q=0;q<3;q++)
                if(valid_edge(triples[i],p,triples[j],q,3))t|=b(3*p+q);
            joins[i][j]=t;
        }
        map<Trio,int> classes;
        for(int i=0;i<n;i++){
            const Trio& r=pool[i].cells;
            auto [it,add]=classes.emplace(r,domains.size());
            if(add){
                vector<int> d;
                for(int t=0;t<h;t++){
                    bool fit=true;
                    for(int j=0;j<3;j++)if(!(r[j]&b(triples[t][j]/2)))fit=false;
                    if(fit)d.push_back(t);
                }
                domains.push_back(d);
            }
            which[i]=it->second;
            int sign=0;
            for(int t:domains[which[i]]){
                int d=det(triples[t][0],triples[t][1],3);
                if(abs(d)!=1||(sign&&sign!=d)){sign=0;break;}
                sign=d;
            }
            forced[i]=sign;
        }
        int m=domains.size();
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            M t=0;
            for(int a:domains[i]){
                for(int d:domains[j])t|=joins[a][d];
                if(t==511)break;
            }
            compatibleCells[i][j]=t;
        }
    }

    int a[54],d[54];
    S join[81],incident[12],excluded[54],edge[12][12],banned[54][54];
    U tuples[4096],covers[54],usingSlot[12];
    long long entered=0,partial=0,complete=0,good=0;
    void prepare(){
        for(int t=0;t<81;t++)for(int x=0,y=t;x<4;x++,y/=3)usingSlot[3*x+y%3]|=bit(t);
        for(int key=0;key<4096;key++){
            U t=bit(81)-1;
            for(int j=0;j<4;j++){
                U slots=0;each((key>>(j*3))&7,[&](int k){slots|=usingSlot[3*j+k];});
                t&=slots;
            }
            tuples[key]=t;
        }
        int e=0;
        for(int i=0;i<4;i++)for(int j=0;j<i;j++)
        for(int x=3*i;x<3*i+3;x++)for(int y=3*j;y<3*j+3;y++){
            a[e]=x;d[e]=y;
            edge[x][y]=edge[y][x]=sb(e);
            incident[x]|=sb(e);incident[y]|=sb(e);
            covers[e]=usingSlot[x]&usingSlot[y];
            for(U t=covers[e];t;t&=t-1)join[low(t)]|=sb(e);
            excluded[e]=S(511)<<(9*(e/9));
            ++e;
        }
        assert(e==54);
        for(int i=0;i<54;i++)for(int j=0;j<54;j++){
            int p=a[i],q=d[i],u=a[j],v=d[j];
            if(q/3==u/3||q/3==v/3)swap(p,q);
            if(p/3==v/3)swap(u,v);
            if(p/3!=u/3||q/3==v/3)continue;
            if(p==u){
                for(int l=0;l<3;l++)banned[i][j]|=edge[q][3*(v/3)+l]|edge[v][3*(q/3)+l];
            }else banned[i][j]=edge[q][v];
        }
    }
    // Around each label, directed hits have even codes and the open
    // gaps between them odd codes. Two hits determine the third gap.
    void positions(int i){
        auto& r=pool[i];
        for(int g=0;g<3;g++){
            auto& out=ranks[i][g];
            int lo=-1,hi=-1,free=-1;
            for(int j=0;j<3;j++){
                M hit=(r.detail[j]>>(8*g))&255;
                if(!hit){out[j]=-1;free=j;continue;}
                int k=fst(hit);
                int p=(k/4+(k%4<2?6:0)+(k%2?0:4))%8;
                if(lo<0)lo=p;else hi=p;
                out[j]=2*p;
            }
            if(hi>=0){
                if((hi-lo+8)%8!=3)swap(lo,hi);
                assert((hi-lo+8)%8==3&&free>=0);
                out[free]=(2*lo+11)%16;
            }
            for(int p=0;p<3;p++){
                M z=0;
                for(int k=0;k<16;k++){
                    bool keep=out[p]<0||out[p]==k;
                    for(int l=0;l<3;l++)if(l!=p&&out[l]>=0&&!apart(k,out[l],2))keep=false;
                    if(keep)z|=b(k);
                }
                if(out[p]<0)assert(z);
                columns[i][g][p]=z;
            }
        }
    }
    bool permit(int i,int p,int j,int q)const{
        auto& r=pool[i];auto& s=pool[j];
        if((r.hit[p]&s.used)||(s.hit[q]&r.used))return false;
        if((((r.hit[p]&0x555u)<<1)|((r.hit[p]&0xaaau)>>1))&s.hit[q])return false;
        if(!(compatibleCells[which[i]][which[j]]&b(3*p+q)))return false;
        for(int g=0;g<3;g++){
            if(!valid_edge(ranks[i][g],p,ranks[j][g],q,2))return false;
            M u=columns[i][g][p],v=columns[j][g][q];
            if(u==65535||v==65535)continue;
            bool possible=false;
            for(M t=u;t&&!possible;t&=t-1)
                for(M k=v;k;k&=k-1)if(apart(fst(t),fst(k),2)){possible=true;break;}
            if(!possible)return false;
        }
        return true;
    }
    void clear(){
        entered=partial=complete=good=passK=square=trial=deep=left=signs=0;
        cache.clear();
    }
    void setup(){
        int n=pool.size();assert(n<=N);
        cellgroups();
        for(int i=0;i<n;i++)positions(i);
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            M t=0,r=0;
            for(int p=0;p<3;p++)for(int q=0;q<3;q++)if(permit(i,p,j,q))t|=b(3*p+q),r|=b(3*q+p);
            compatible[i][j]=t;
            compatible[j][i]=r;
            if(i==j)assert(t==r);
        }
    }
    struct Case{
        const Row* rows[4];
        S ok;
        int c,minimum,fixed;
        const S* bad;
        const Adj* cross;
        U certs[28];
        bool ready;
    } ctx;
    void certificates(){
        ctx.ready=true;
        int n=0;
        for(int t=0;t<ctx.c;t++){
            U w=0;
            for(S q=ctx.bad[t];q;q&=q-1){
                int f=first(q),k=0;
                for(int j=0;j<4;j++)k|=ctx.rows[j]->possible[f]<<(3*j);
                w|=tuples[k];
            }
            ctx.certs[n++]=w;
        }
        for(int i=0;i<4;i++)for(int j=0;j<3;j++){
            M hits=ctx.rows[i]->hit[j];
            each(hits,[&](int l){
                S allow=chosen[l]&ctx.ok;
                each(hits^b(l),[&](int z){allow&=~chosen[z];});
                U w=0;
                for(S q=allow;q;q&=q-1){
                    int f=first(q),k=0;
                    for(int t=0;t<4;t++)k|=(t==i?b(j):ctx.rows[t]->possible[f])<<(3*t);
                    w|=tuples[k];
                }
                ctx.certs[n++]=w;
            });
        }
        assert(n==ctx.fixed);
    }
    // Graph indices 0..9 are leaves (skipping the unused pair),
    // 10..21 row slots, 22..24 labels, 25 the external normal.
    using G=array<M,26>;
    G g{};
    long long passK=0,square=0,trial=0,deep=0,left=0;
    static void link(G& graph,int i,int j){graph[i]|=b(j);graph[j]|=b(i);}
    void add(int i,int j){link(g,i,j);}
    static M context(int i){return i<10?3u<<(i&~1):7u<<(i-(i-10)%3);}
    static int ind(int i){return i<4*single+2?i:i-2;}
    void make(S present){
        g.fill(0);
        for(int i=0;i<12;i++)if(!(omitted&b(i))){
            add(ind(i),ind(i^1));add(ind(i),22+i/4);
            each((*ctx.cross)[i],[&](int j){add(ind(i),ind(j));});
        }
        for(int j=0;j<3;j++)add(22+j,25);
        for(int j=0;j<4;j++)for(int i=0;i<3;i++){
            int u=10+3*j+i;
            add(u,10+3*j+(i+1)%3);each(ctx.rows[j]->hit[i],[&](int p){add(u,ind(p));});
        }
        for(S t=present;t;t&=t-1)add(10+a[first(t)],10+d[first(t)]);
    }
    bool frame()const{
        int K[22]{};
        for(int i=0;i<22;i++){
            if(i>=10&&!ctx.rows[(i-10)/3]->hit[(i-10)%3])continue;
            K[i]=pop(g[i])-2+(i<10&&(i/2!=2*single));
            if(K[i]>6)return false;
            for(M t=g[i]&(b(i)-1)&~context(i);t;t&=t-1)if(K[i]+K[fst(t)]>8)return false;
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
        if((p|q)>=b(22))return false;
        for(M t=p;t;t&=t-1)for(M u=q;u;u&=u-1){
            int i=fst(t),j=fst(u);if(i<10&&j<10)return false;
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
        if(tst.refuted(n,sample.data(),128,10000000))return;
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
    static int base(int i){
        return i<10?i/2:5+(i-10)/3;
    }
    static int unpack(int i){
        return i<4*single+2?i:i+2;
    }
    static int label(int i){
        return unpack(i)/4;
    }
    static int next(int i,int step){
        if(i<10){
            int f=(step+(i%2))%3;
            return f==2?22+label(i):(i&~1)+f;
        }
        return 10+3*((i-10)/3)+(i-10+step)%3;
    }
    Tables orderSet[3]{};
    bool sign(){
        Parity p;
        fill_n(p.seen,p.N,false);
        for(int i=0;i<22;i++)if(!p.set(i,25,false))return false;
        for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(!p.set(22+i,22+j,form))return false;
        for(int i=0;i<10;i++){
            int u=label(i);
            if(!(i%2)&&!p.orientation(i/2,true))return false;
            for(int j=0;j<3;j++)if(j!=u&&!p.set(i,22+j,(dir(j,u)<0)^(i%2)))return false;
            for(int j=0;j<i;j++){
                if(i/2==j/2)continue;
                int v=label(j);
                if(u==v){
                    if(!p.set(i,j,(i%2)==0&&(j%2)==1))return false;
                    continue;
                }
                int w=u+v==2?2:min(u,v);
                int x=unpack(i)%4,y=unpack(j)%4;
                if(dir(u,v)<0)swap(x,y);
                Tables z=negative[x][y]&orderSet[w];
                if((!z||z==orderSet[w])&&!p.set(i,j,bool(z)))return false;
            }
        }
        for(int r=0;r<4;r++){
            int id=int(ctx.rows[r]-pool.data());
            if(forced[id]&&!p.orientation(r+5,forced[id]<0))return false;
            for(int k=0;k<3;k++)for(int a=0;a<3;a++){
                M hit=(ctx.rows[r]->detail[a]>>(8*k))&255;
                if(!hit)continue;
                int sa=fst(hit)%2?1:-1;
                if(!p.set(10+3*r+a,22+k,sa<0))return false;
                int d=(a+1)%3,e=(a+2)%3;
                M other=(ctx.rows[r]->detail[d]>>(8*k))&255;
                if(!other)continue;
                int sd=fst(other)%2?1:-1;
                int z=det(ranks[id][k][a],ranks[id][k][d],2);
                assert(abs(z)==1);
                if(!p.projected(5+r,10+3*r+e,22+k,sa*sd*z<0))return false;
            }
        }
        for(int i=0;i<22;i++)for(M s=g[i]&(b(i)-1);s;s&=s-1){
            int j=fst(s);
            if(base(i)==base(j))continue;
            if(!p.contact(i,next(i,1),next(i,2),j,next(j,1),next(j,2),base(i),base(j)))return false;
        }
        auto distinct=[&](int i,int j){
            if(i==j)return false;
            if(i>=22||j>=22)return true;
            if(i<10&&j<10)return true;
            if(base(i)==base(j))return true;
            if(i<10||j<10){
                int k=label(min(i,j));
                if(ctx.rows[(max(i,j)-10)/3]->side&(255u<<(8*k)))return true;
            }
            return !mergeable(b(i),b(j));
        };
        for(int i=0;i<22;++i)for(M s=g[i]&(b(i)-1);s;s&=s-1){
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
        for(int i=0;i<10;i+=2)if(!p.tri(i,i+1,22+label(i),g))return false;
        for(int i=10;i<22;i+=3)if(!p.tri(i,i+1,i+2,g))return false;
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
                int a=t<5?2*t:10+3*(t-5);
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

    long long signs=0;
    void final(S present){
        make(present);if(!frame())return;
        ++passK;
        if(!sign())return;
        ++signs;
        G pre{};for(int i=0;i<26;i++)pre[i]=b(i);
        check(g,pre,26);
    }
    U witnesses[7]{};

    void visit(U live,U free,S choice,S present,M need,int n){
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
        S ask=0;int least=7;
        for(U t=live;t;t&=t-1){
            S m=choice&join[low(t)];
            if(!m)return;
            int k=cnt(m);if(k<least)ask=m,least=k;
        }
        for(;ask;ask&=ask-1){
            int e=first(ask);choice&=~sb(e);
            S next=choice&~excluded[e];
            for(S t=present;t;t&=t-1)next&=~banned[e][first(t)];
            bool safe=true;
            U old[6];int t=n-ctx.fixed;
            for(int j=0;j<t;j++){
                old[j]=witnesses[j];
                if(!(witnesses[j]&=~covers[e]))safe=false;
            }
            witnesses[t]=live&covers[e];
            if(safe)visit(live&~covers[e],free&~covers[e],next,present|sb(e),need&~(b(a[e])|b(d[e])),n+1);
            for(int j=0;j<t;j++)witnesses[j]=old[j];
        }
    }
    void run(const Adj& edges,S ok,const S*bad,int c,int minimum,int i,int j,int k,int l){
        ++entered;
        ctx.c=c;ctx.fixed=c;ctx.minimum=minimum;ctx.bad=bad;ctx.cross=&edges;
        ctx.ok=ok;ctx.ready=false;
        int rows[]={i,j,k,l};
        M need=0;S choice=0;
        int offset=0;
        for(int x=0;x<4;x++){
            const Row& r=pool[rows[x]];
            ctx.rows[x]=&r;ctx.fixed+=r.cost;
            for(int y=0;y<x;y++,offset+=9)choice|=S(compatible[rows[x]][rows[y]])<<offset;
            for(int y=0;y<3;y++)if(!r.hit[y])need|=b(3*x+y);
        }
        for(M u=need;u;u&=u-1)if(!(choice&incident[fst(u)]))return;
        U live=0;
        for(S t=ok;t;t&=t-1){
            int z=first(t);
            int key=pool[i].possible[z]+8*pool[j].possible[z]+64*pool[k].possible[z]+512*pool[l].possible[z];
            live|=tuples[key];
        }
        visit(live,bit(81)-1,choice,0,need,ctx.fixed);
    }
    void report(){
        printf(" %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
               partial,complete,good,passK,signs,square,trial,deep,left);
    }
} audit;

struct Stats{
    long long cross=0,rows=0,ok=0,pre=0,combs=0,filtered=0;
    void print(int d)const{
        printf("%d %d %lld %lld %lld %lld %lld %lld",form+single,d,cross,rows,ok,pre,combs,filtered);
    }
} stats[10];

// A fixed diagram of cross contacts. Build its row pool, select
// multisets of four rows and hand candidate quadruples to Audit.
struct Solver{
    Adj cross{},g{};
    Tables use[3]{};
    M side=0;
    S ok=~S(0),bad[9]{};
    int c=0;
    vector<int> rows;
    void add(int i,int j,M t){
        use[(i+j==2)?2:i]=crossorders[t];assert(crossorders[t]);
        each(t,[&](int k){
            int a=4*i+k/4,d=4*j+k%4;
            assert(dir(i,j)==1);
            cross[a]|=b(d);cross[d]|=b(a);
            side|=demand(a,d%2==0)|demand(d,a%2==1);
            bad[c]=chosen[a]&chosen[d];ok&=~bad[c];++c;
        });
    }
    bool canonical()const{
        for(int rev=0;rev<2;rev++)for(int rot=0;rot<(form?3:1);rot++)for(int flip=0;flip<2;flip++){
            Adj alt{};
            auto image=[&](int l){return ((rot+(rev?2-l/4:l/4))%3)*4+((l%4)^(flip?(l/4==single?1:3):0));};
            if(image(4*single)/4!=single)continue;
            for(int i=0;i<12;i++)each(cross[i],[&](int j){alt[image(i)]|=b(image(j));});
            if(alt<cross)return false;
        }
        return true;
    }
    bool good(){
        if(side&dead||!canonical())return false;
        for(int i=0;i<12;i++)g[i]=cross[i]|b(i^1);
        for(int i=0;i<12;i++)for(int j=0;j<i;j++){
            M t=g[i]&g[j];
            if(pop(t)>1||(t&&(g[i]&b(j))))return false;
        }
        S orig[9]{};copy(bad,bad+c,orig);
        for(int i=0;i<c;i++)for(int j=0;j<c;j++)if(i!=j)bad[i]&=~orig[j];
        return true;
    }
    bool allowed(const Row&r)const{
        for(int w=0;w<3;w++)if(!(r.subset[w]&use[w]))return false;
        for(int i=0;i<c;i++)if(!(r.ok&bad[i]))return false;
        for(M x=r.used;x;x&=x-1)if(r.used&cross[fst(x)])return false;
        for(M mask:r.hit)for(M s=mask;s;s&=s-1){
            int i=fst(s);
            S possible=chosen[i]&ok;
            for(M t=mask^b(i);t;t&=t-1){
                int j=fst(t);
                if(cross[i]&b(j^1))return false;
                possible&=~chosen[j];
            }
            if(!possible)return false;
        }
        return true;
    }
    struct Entry{
        int index,cost;
        M side;
        S few,live,full,h[5];
    };
    vector<Entry> ents;
    static constexpr int NB=48;
    using Mask=array<S,NB>;
    int n,w;
    Mask lo[64],cover[24],dense[6];
    int lowcount[64]{},sidecount[24]{};
    int sel[4];
    M protect;
    bool thick;
    bool witnesses(int a,int d,int j,int k)const{
        int ids[]={a,d,j,k};
        S common=~S(0);for(int i:ids)common&=ents[i].live;
        for(int i=0;i<c;i++)if(!(common&bad[i]))return false;
        for(int i=0;i<4;i++){
            S allow=ok;
            for(int t=0;t<4;t++)if(i!=t)allow&=ents[ids[t]].live;
            auto& e=ents[ids[i]];
            for(int t=0;t<e.cost;t++)if(!(e.h[t]&allow))return false;
        }
        return true;
    }
    void test(int i,int j,int k,int l,int minimum){
        audit.run(cross,ok,bad,c,minimum,i,j,k,l);
        ++stats[c].filtered;
    }
    // Covers each still required side and every assignment needing a row with ≤1.
    template<int D>
    void dfs(Mask& avail,M missing,S many,S poss,int must,const Tables* mem){
        int lim=4-D;
        if(must>5*lim||pop(missing)>5*lim+(thick?4:0))return;
        auto& st=stats[c];
        int need=max(0,must-5*(lim-1));
        const Mask* best=&dense[need];int least=n;
        if(!thick)for(M t=missing;t;t&=t-1){
            int d=fst(t);if(sidecount[d]<least)least=sidecount[d],best=&cover[d];
        }
        for(S t=many;t;t&=t-1){
            int d=first(t);if(lowcount[d]<least)least=lowcount[d],best=&lo[d];
        }
        if(!least)return;
        Mask next;
        if constexpr(D==3){
            for(int k=0;k<w;k++){
                S v=avail[k]&dense[need][k];if(!v)continue;
                for(S t=many;t&&v;t&=t-1)v&=lo[first(t)][k];
                if(!thick)for(M t=missing;t&&v;t&=t-1)v&=cover[fst(t)][k];
                for(;v;v&=v-1){
                    int j=k*64+first(v);
                    auto& r=pool[ents[j].index];
                    if(thick&&pop(missing&~r.side)>4)continue;
                    bool allowed=true;
                    for(int t=0;t<3;t++)if(!(mem[t]&r.subset[t]))allowed=false;
                    if(!allowed)continue;
                    int a=sel[0],d=sel[1],f=sel[2];
                    M lack=all&~(side|ents[a].side|ents[d].side|ents[f].side|r.side);
                    M m=(lack|(lack>>2))&0x333333u;
                    int threshold=6;
                    if(thick){
                        if(pop(m)<2||((lack>>1)&lack&0x555555u))continue;
                        int hits=ents[a].cost+ents[d].cost+ents[f].cost+r.cost+c;
                        threshold=29;
                        if((m&(255u<<(8*single)))||(((m>>4)&m)&0x030303u))threshold=32;
                        if(hits+6<threshold)continue;
                    }else if(lack)threshold=(m&(255u<<(8*single)))?20:17;
                    else if(protect!=5u)continue;
                    ++st.combs;
                    if(!witnesses(a,d,f,j))continue;
                    S live=poss&r.ok&ok;
                    S none=live,one=0,allfull=live;
                    for(int x:{a,d,f,j}){
                        S q=ents[x].few;
                        one=(one&~q)|(none&q);none&=~q;
                        S z=ents[x].full|q;
                        allfull&=z;
                    }
                    if(one&allfull)continue;
                    for(int t=0;t<3;t++)audit.orderSet[t]=mem[t]&r.subset[t];
                    test(ents[a].index,ents[d].index,ents[f].index,ents[j].index,threshold);
                }
            }
        }else{
            for(int k=0;k<w;k++)next[k]=avail[k]&dense[need][k];
            for(int k=0;k<w;k++){
                for(S v=next[k]&(*best)[k];v;v&=v-1){
                    int j=k*64+first(v);
                    auto& e=ents[j];auto& r=pool[e.index];
                    M remain=missing&~r.side;
                    if(pop(remain)>5*(lim-1)+(thick?4:0))continue;
                    Tables x[3];
                    if(!(x[0]=mem[0]&r.subset[0])||!(x[1]=mem[1]&r.subset[1])||!(x[2]=mem[2]&r.subset[2]))continue;
                    S survive=poss&r.ok;bool allowed=true;
                    for(int t=0;t<c;t++)if(!(survive&bad[t]))allowed=false;
                    if(!allowed)continue;
                    sel[D]=j;
                    if constexpr(D==2)++st.pre;
                    dfs<D+1>(next,remain,many&~r.few,survive,must-r.cost,x);
                    next[k]^=sb(j%64);
                }
            }
        }
    }
    // The thin case permits at most one repair. The other requires
    // at least 23 hits and cross contacts together.
    void combine(){
        n=rows.size();w=(n+63)/64;assert(w<=NB);
        int mx=0;
        for(int i=0;i<n;i++){
            auto& r=pool[rows[i]];
            mx=max(mx,r.cost);
            Entry e{rows[i],r.cost,r.side,r.few,r.ok,r.full,{}};
            int h=0;
            for(M t:r.hit)for(M z=t;z;z&=z-1){
                int l=fst(z);S q=chosen[l]&ok;
                for(M k=t^b(l);k;k&=k-1)q&=~chosen[fst(k)];
                e.h[h++]=q;
            }
            ents.push_back(e);
            auto add=[&](Mask& m){m[i/64]|=sb(i%64);};
            each(r.side,[&](int t){add(cover[t]);++sidecount[t];});
            for(S q=ok&r.few;q;q&=q-1)add(lo[first(q)]),++lowcount[first(q)];
            for(int k=0;k<=r.cost;k++)add(dense[k]);
        }
        {
            thick=false;
            for(int i=0;i<24;i++)if(!(i&2)&&!(dead&b(i))){
                protect=5u<<i;
                if((side&protect)==protect&&i)continue;
                dfs<0>(dense[0],all&~(side|protect),ok,~S(0),0,use);
            }
        }
        if(4*mx+c>=23){
            thick=true;
            dfs<0>(dense[0],all&~side,ok,~S(0),23-c,use);
        }
    }

    void run(){
        if(!good())return;
        auto& st=stats[c];++st.cross;
        M total=side;
        for(int i=0;i<(int)pool.size();i++){
            auto& r=pool[i];
            if(pop(side|r.side)+15<16)continue;
            if(allowed(r))rows.push_back(i),total|=r.side;
        }
        if(pop(total)<16)return;
        st.rows+=rows.size();++st.ok;combine();
    }
};
int main(int argc,char**argv){
#ifdef NDEBUG
    fprintf(stderr,"Use assertions.\n");
    return 2;
#endif
    // Optional shape and inclusive range of cross counts. Shape zero
    // means all three, and without a range the full 0..7 is used.
    int shape=argc>1?atoi(argv[1]):0;
    int lo=argc>2?atoi(argv[2]):0;
    int hi=argc>3?atoi(argv[3]):7;
    assert(0<=shape&&shape<=3&&0<=lo&&lo<=hi&&hi<=7);
    for(int t=0;t<64;t++)for(int p=0;p<6;p++)chosen[2*p+((t>>p)&1)]|=sb(t);
    audit.prepare();
    int status=0;
    for(form=0;form<2;form++)for(single=form?2:1;single<=2;single++){
        if(shape&&shape!=form+single)continue;
        omitted=3u<<(single*4+2);dead=15u<<(single*8+4);all=(b(24)-1)^dead;
        tables();rowgen();audit.setup();
        fill(stats,stats+10,Stats{});
        auto list=crosses();
        for(int h=lo;h<=hi;h++){
            audit.clear();
            for(M a:list)for(M d:list)for(M e:list){
                if(pop(a)+pop(d)+pop(e)!=h)continue;
                Solver s{};
                s.add(0,1,a);s.add(1,2,d);
                if(form)s.add(2,0,e);else s.add(0,2,e);
                s.run();
            }
            assert(stats[h].filtered==audit.entered);
            stats[h].print(h);audit.report();fflush(stdout);
            if(audit.left)status=1;
        }
    }
    return status;
}
