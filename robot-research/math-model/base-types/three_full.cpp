// 056ao5. Nine contexts with three full triples and six active pairs.
// Output presents unresolved graphs for three_full_aliases.py.
#ifdef NDEBUG
#error Enable assertions
#endif
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <string_view>

namespace {
using namespace std;
using Wide = unsigned __int128;
using Mask = unsigned;
constexpr int B=6,R=9,N=R+B,K=N+B,X=K+B;
constexpr Mask All=(1u<<27)-1, Full=511;
constexpr Mask bit(int x){return 1u<<x;}
int pop(Mask& t){
    int i=countr_zero(t);
    t&=t-1;
    return i;
}

// Roots 0..8, longs 9..14, shorts 15..20.
// A mask s on roots represents the 27-bit union cube[s] of cells.
// Masks representing all cells are identified with Full.
Mask reach[N],par[N],s[N],cube[512],gp[1296][512];
int weight[512],ng;
void init(){
    for(int j=0;j<27;j++)for(int k=0;k<3;k++){
        int i=(j/(k==0?1:k==1?3:9))%3;
        reach[k*3+i]|=bit(j);
        s[k*3+i]=bit(k*3+i);
    }
    for(int k=1;k<512;k++){
        cube[k]=cube[k&(k-1)]|reach[countr_zero((unsigned)k)];
        weight[k]=512*popcount(cube[k])+(cube[k]==All?Full:k);
    }
    array<int,3>a={0,1,2};
    do{
        array<int,3>p[3]={{0,1,2},{0,1,2},{0,1,2}};
        do{do{do{
            Mask *q=gp[ng++];
            for(int k=1;k<512;k++){
                int i=countr_zero((unsigned)k);
                q[k]=q[k&(k-1)]|bit(a[i/3]*3+p[i/3][i%3]);
            }
        }while(next_permutation(p[2].begin(),p[2].end()));
        }while(next_permutation(p[1].begin(),p[1].end()));
        }while(next_permutation(p[0].begin(),p[0].end()));
    }while(next_permutation(a.begin(),a.end()));
    assert(ng==1296);
}

int group[B+1][1296],gsize[B+1];
bool canon(int m,Mask k){
    int p=m-R,n=0;
    for(int i=0;i<gsize[p];i++){
        int u=group[p][i];
        Mask h=gp[u][k];
        if(h<k)return false;
        if(h==k)group[p+1][n++]=u;
    }
    gsize[p+1]=n;
    return true;
}
int priority(Mask v){return weight[v];}

int singles;
Mask adj[K];
long long tested[3],signed_graphs,calls,leaves,boxes,retried,extra,residual,visits[N+1];

// For the interval test add a normal per binary pair and x.
// Labels of coincident rays are allowed.
struct Geometry {
    using Box=cosine::Box;
    static constexpr int One=cosine::One;
    using Triple=array<int,3>;
    vector<Triple> sums, products;
    vector<array<int,2>> pairs;
    int steps;
    bool retry,gram;

    void build(Box& b){
        using cosine::number;
        Mask g[X+1]{};
        copy_n(adj,K,g);
        for(int i=R;i<N;i++){
            int h=i+2*B;
            g[h]=bit(i)|bit(i+B)|bit(X);
            g[i]|=bit(h);
            g[i+B]|=bit(h);
            g[X]|=bit(h);
        }
        sums.clear(); pairs.clear(); products.clear();
        for(int i=0;i<=X;i++)for(int j=0;j<i;j++){
            assert(bool(g[i]&bit(j))==bool(g[j]&bit(i)));
            bool edge=g[i]&bit(j);
            b[number(i,j)]={0,edge?0:One};
            if(!edge)continue;
            Mask u=g[i]&g[j];
            if(!u)for(int k=0;k<=X;k++)if(k!=i&&k!=j)
                pairs.push_back({number(k,i),number(k,j)});
            for(Mask t=u&(bit(j)-1);t;){
                int k=pop(t);
                for(int v=0;v<=X;v++)if(v!=i&&v!=j&&v!=k)
                    sums.push_back({number(v,i),number(v,j),number(v,k)});
            }
            for(Mask t=g[i]&~g[j]&~bit(j);t;){
                int k=pop(t);
                for(Mask q=g[j]&~g[i]&~bit(i);q;){
                    int v=pop(q);
                    products.push_back({number(k,j),number(i,v),number(k,v)});
                }
            }
        }
        // Every long option has height at most 1/2.
        for(int i=R;i<N;i++)b[number(i,X)].hi=One/2;
        // Count projection steps to both ends of a terminal conflict.
        int d[N][N];
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)
            d[i][j]=(i==j?0:(par[j]&bit(i))?1:99);
        for(int k=R;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)
            d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
        constexpr int cap[]={0,0,113,201,258,297,326,347};
        for(int i=0;i<N;i++){
            int t=99;
            for(int j=0;j<N;j++)for(int k=j+1;k<N;k++)
                if((adj[j]&bit(k))&&(k>=R||j/3!=k/3))
                    t=min(t,d[i][j]+d[i][k]);
            if(t<=7)b[number(i,X)].hi=int(cosine::Wide(cap[t])*One/1000+1);
        }
    }


    // If j,z are perpendicular to i, project x to i^perp.
    // The three squared cosines in this plane satisfy the
    // real two-dimensional Gram relation.
    using Int=cosine::Interval;
    using Large=cosine::Wide;
    static int root(Large x){
        int r=(int)__builtin_sqrt(double(x));
        while(Large(r)*r>x)--r;
        while(Large(r+1)*(r+1)<=x)++r;
        return r;
    }
    static Int turn(Int a,Int b,bool opposite){
        if(!opposite)b=b.complement();
        int lo=root(Large(a.lo)*b.lo)-root(Large(One-a.lo)*(One-b.lo))-1;
        int hi=root(Large(a.hi)*b.hi)-root(Large(One-a.hi)*(One-b.hi))+1;
        int small=max(0,max(lo,-hi)),big=max(-lo,hi);
        Int t={cosine::down(Large(small)*small,One),min(One,cosine::up(Large(big)*big,One))};
        return opposite?t:t.complement();
    }
    static bool cond(Int &a,Int b,Int c){
        Int d=turn(b,c,true), e=turn(b,c,false);
        bool first=d.meet(a.lo,a.hi),second=e.meet(a.lo,a.hi);
        if(first&&second)a={min(d.lo,e.lo),max(d.hi,e.hi)};
        else if(first)a=d;
        else if(second)a=e;
        return first||second;
    }
    bool turns(Box& b){
        using cosine::number;
        for(int i=0;i<K;i++){
            Int h=b[number(X,i)].complement();
            int mate=i<R?-1:i<N?i+B:i-B;
            Mask q=adj[i]^(mate>=0?bit(mate):0);
            for(Mask t=q;t;){
                int j=pop(t);
                for(Mask u=t;u;){
                    int z=pop(u);
                    if(i<R&&j/3==i/3&&z/3==i/3)continue;
                    Int& w=b[number(j,z)];
                    Int& a=b[number(j,X)];
                    Int& c=b[number(z,X)];
                    Int p={0,One},r=p;
                    if(!cosine::factor(p,h,a)||!cosine::factor(r,h,c))return false;
                    if(!cond(w,p,r)||!cond(p,w,r)||!cond(r,w,p))return false;
                    if(!a.meet(cosine::down(Large(p.lo)*h.lo,One),cosine::up(Large(p.hi)*h.hi,One))||
                       !c.meet(cosine::down(Large(r.lo)*h.lo,One),cosine::up(Large(r.hi)*h.hi,One)))return false;
                }
            }
        }
        return true;
    }

    bool test(Box b,int depth){
        ++boxes;
        long long previous=-1;
        for(int pass=0;pass<(retry?32:18);pass++){
            long long size=0;
            for(auto [i,j,k]:sums){
                auto &a=b[i],&d=b[j],&c=b[k];
                if(!a.meet(One-d.hi-c.hi,One-d.lo-c.lo)||
                   !d.meet(One-a.hi-c.hi,One-a.lo-c.lo)||
                   !c.meet(One-a.hi-d.hi,One-a.lo-d.lo))return true;
            }
            for(auto [i,j]:pairs)
                if(!b[i].meet(0,One-b[j].lo)||!b[j].meet(0,One-b[i].lo))return true;
            for(auto [i,j,k]:products)
                if(!cosine::product(b[i],b[j],b[k]))return true;
            for(int i=0;i<X*(X+1)/2;i++)size+=b[i].hi-b[i].lo;
            if(gram && pass%2==1 && !turns(b))return true;
            if(previous>=0 && previous-size<=(retry?16:512))break;
            previous=size;
        }
        if(!depth||++steps>100000)return false;
        int split=-1,width=1;
        for(int i=(retry?0:R);i<N;i++){
            int j=cosine::number(i,X);
            if(b[j].hi-b[j].lo>width){
                width=b[j].hi-b[j].lo; split=j;
            }
        }
        if(split<0)return false;
        int mid=(b[split].lo+b[split].hi)/2;
        Box other=b;
        b[split].hi=other[split].lo=mid;
        return test(b,depth-1)&&test(other,depth-1);
    }
    bool refuted(){
        Box b{};
        build(b);
        steps=0;
        gram=retry=false;
        if(test(b,64))return true;
        ++retried;
        steps=0;
        retry=true;
        if(test(b,64))return true;
        ++extra;
        gram=true;
        steps=0;
        return test(b,64);
    }
} geometry;


// Any permitted equality of slots in a formal square has to
// involve a full context. Two contexts linked by a contact
// cannot share a ray.
int context(int x){
    if(x<R)return x/3;
    return (x<N?x:x-B)-6;
}
Mask slots(int x){
    if(x<R)return 7u<<(3*(x/3));
    if(x>=N)x-=B;
    return bit(x)|bit(x+B);
}
bool linked(int a,int b){
    if(context(a)==context(b))return true;
    Mask t=slots(a),u=slots(b);
    while(t)if(adj[pop(t)]&u)return true;
    return false;
}
bool mayEqual(int a,int b){
    return (a<R||b<R)&&!linked(a,b);
}
bool allowed(int x,int y){
    if(linked(x,y))return false;
    for(Mask t=adj[x];t;){
        int a=pop(t);
        for(Mask u=adj[a]&adj[y];u;){
            int b=pop(u);
            if(context(x)==context(a)||context(a)==context(b)||
               context(b)==context(y))return false;
            if(!mayEqual(x,b)&&!mayEqual(a,y))return false;
        }
    }
    return true;
}
void toggle(int x,int y){
    adj[x]^=bit(y);
    adj[y]^=bit(x);
}

// Necessary signs at a full cover. Each sign is written as an
// affine expression over F_2, with constant term in bit zero.
// The unknowns are the determinants of pairs of projected directions.
namespace signs {
constexpr Wide unknown=~Wide(0);
Wide pivot[110],normal[110],dot[K][K];
int changes;

// Require a parity expression to vanish.
bool require(Wide w){
    while(w>1){
        int i=(w>>64)?127-countl_zero((uint64_t)(w>>64)):63-countl_zero((uint64_t)w);
        if(!pivot[i]){
            pivot[i]=w;
            ++changes;
            return true;
        }
        w^=pivot[i];
    }
    return !w;
}
Wide reduce(Wide w){
    Wide q=w&1;
    auto lo=(uint64_t)w&~uint64_t(1), hi=(uint64_t)(w>>64);
    while(lo){q^=normal[countr_zero(lo)];lo&=lo-1;}
    while(hi){q^=normal[64+countr_zero(hi)];hi&=hi-1;}
    return q;
}
int direction(int i){return i>=N?i-B:i;}
Wide det(int a,int b){
    int i=direction(a),j=direction(b);
    int constant=(a>=N)^(b>=N);
    if(i>j){swap(i,j);constant^=1;}
    assert(i!=j);
    return (Wide(1)<<(1+j*(j-1)/2+i))^constant;
}
bool cycle(int i,int j,int k){
    return require(det(i,j)^det(j,k))&&require(det(i,j)^det(k,i));
}
bool force(int a,int b,Wide z){
    if(adj[a]&bit(b))return false;
    if(dot[a][b]!=unknown)return require(dot[a][b]^z);
    ++changes;
    dot[a][b]=dot[b][a]=z;
    return true;
}

bool test(){
    changes=0;
    fill_n(pivot,110,Wide(0));
    for(auto &t:dot)fill_n(t,K,unknown);
    int low=-1,m=-30; // twice the number of contacts at the end
    for(int i=0;i<K;i++){
        m+=popcount(adj[i]);
        if(i>=R&&popcount(adj[i])==2){
            int j=direction(i);
            if(low>=0&&low!=j)return true; // no sign test needed here
            low=j;
        }
        dot[i][i]=0;
        if(i>=N)for(int j=N;j<K;j++)dot[i][j]=0;
        for(Mask t=adj[i];t;){
            int j=pop(t);
            if(i>=R&&context(i)!=context(j)){
                int k=i<N?i+B:i-B;
                dot[k][j]=dot[j][k]=0;
                if(j>=R){
                    int l=j<N?j+B:j-B;
                    dot[k][l]=dot[l][k]=0;
                }
            }
            if(j<i)for(Mask a=adj[i]&adj[j]&(bit(j)-1);a;)
                if(!cycle(i,j,pop(a)))return false;
        }
    }

    // One deficiency and fewer than 27 contacts require blockers
    // on both sides at every other pair.
    if(low>=0&&m<54){
        for(int i=R;i<K;i++)if(direction(i)!=low&&popcount(adj[i])==3){
            Mask t=adj[i]^bit(i<N?i+B:i-B);
            int a=pop(t),b=pop(t);
            if(!cycle(i,a,b))return false;
        }
        if(popcount(adj[low])==2&&popcount(adj[low+B])==2){
            int a=countr_zero(adj[low]^bit(low+B));
            int b=countr_zero(adj[low+B]^bit(low));
            if(!require(det(low,a)^det(low,b)))return false;
        }
    }

    // Three-edge signs. Determinants of two distinct neighbours
    // at a common active ray never vanish.
    for(int i=0;i<K;i++)for(Mask t=adj[i]&(bit(i)-1);t;){
        int j=pop(t);
        for(Mask u=adj[i]^bit(j);u;){
            int a=pop(u);
            if(mayEqual(a,j))continue;
            for(Mask v=adj[j]^bit(i);v;){
                int b=pop(v);
                if(mayEqual(b,i))continue;
                if(!force(a,b,det(a,j)^det(i,b)))return false;
            }
        }
    }

    for(int pass=0;pass<6;pass++){
        int old=changes;
        for(int i=1;i<110;i++){
            Wide b=Wide(1)<<i;
            normal[i]=pivot[i]?reduce(pivot[i]^b):b;
        }
        Wide E[K][K]{};
        for(int i=0;i<K;i++)for(int j=0;j<K;j++){
            if(dot[i][j]!=unknown)dot[i][j]=reduce(dot[i][j]);
            if(direction(i)!=direction(j))E[i][j]=reduce(det(i,j));
        }
        for(int i=0;i<K;i++)for(Mask t=adj[i];t;){
            int a=pop(t);
            for(Mask u=t;u;){
                int b=pop(u);
                if(mayEqual(a,b))continue;
                assert(direction(a)!=direction(b));

                // Order within the semicircle opposite i.
                if(direction(i)!=direction(a)&&direction(i)!=direction(b)){
                    Wide f=E[i][a],g=E[i][b],h=E[a][b];
                    if(f==g&&!force(a,b,0))return false;
                    if(f==(g^1)&&!require(f^h))return false;
                    if((f==(h^1)||g==h)&&!require(f^g))return false;
                }

                // Dot products against a third neighbour of i.
                for(Mask v=u;v;){
                    int c=pop(v);
                    if(mayEqual(a,c)||mayEqual(b,c))continue;
                    assert(direction(a)!=direction(c)&&direction(b)!=direction(c));
                    for(int z=0;z<K;z++){
                        Wide r=dot[a][z],s=dot[b][z],t=dot[c][z];
                        if(r!=unknown&&s!=unknown&&(r^E[b][c])==(s^E[c][a]))
                            if(!force(c,z,E[a][b]^E[b][c]^r^1))return false;
                        if(r!=unknown&&t!=unknown&&(r^E[b][c])==(t^E[a][b]))
                            if(!force(b,z,E[c][a]^E[b][c]^r^1))return false;
                        if(s!=unknown&&t!=unknown&&(s^E[c][a])==(t^E[a][b]))
                            if(!force(a,z,E[b][c]^E[c][a]^s^1))return false;
                    }
                }
            }
        }

        // Every active ray has a positive dot product with some
        // member of each context.
        for(int j=R;j<N;j++)for(int i=0;i<K;i++){
            Wide x=dot[i][j],y=dot[i][j+B];
            if(x==1||(x==y&&x!=unknown))if(!force(i,j+B,0))return false;
            if(y==1||(x==y&&x!=unknown))if(!force(i,j,0))return false;
        }
        for(int j=0;j<R;j++)for(int i=0;i<K;i++){
            int a=j/3*3+(j+1)%3,b=j/3*3+(j+2)%3;
            if((dot[i][a]==1||(adj[i]&bit(a)))&&(dot[i][b]==1||(adj[i]&bit(b))))
                if(!force(i,j,0))return false;
        }
        // Pluecker relation on four distinct projected lines.
        for(int a=0;a<N;a++)for(int b=0;b<a;b++)
            for(int c=0;c<b;c++)for(int d=0;d<c;d++){
                Wide x=E[a][b]^E[c][d],y=1^E[a][c]^E[b][d],z=E[a][d]^E[b][c];
                if(x==y&&!require(x^z^1))return false;
                if(x==z&&!require(x^y^1))return false;
                if(y==z&&!require(x^y^1))return false;
            }
        if(changes==old)return true;
    }
    return true;
}
} // namespace signs

// For each cell, which single projection edge deletions
// make a given long option unreachable?
using Cuts=array<uint64_t,27>;
Cuts loss[N], start;
uint64_t projections;
void deletionEffects(){
    projections=0;
    start.fill(0);
    int link=0;
    for(int i=R;i<N;i++){
        loss[i].fill(0);
        Mask seen=0;
        for(Mask t=par[i];t;){
            int p=pop(t);
            assert(link<64);
            uint64_t e=uint64_t(1)<<link++;
            projections|=e;
            for(Mask w=reach[p];w;){
                int j=pop(w);
                uint64_t q=loss[p][j]|e;
                start[j]|=e;
                if(seen&bit(j))loss[i][j]&=q;
                else loss[i][j]=q;
                seen|=bit(j);
            }
        }
        assert(seen==reach[i]);
    }
}
bool essential(Cuts &s,int x,int y,Mask hit){
    while(hit){
        int j=pop(hit);
        s[j]&=loss[x][j]|loss[y][j];
    }
    uint64_t w=0;
    for(uint64_t q:s)w|=q;
    return w==projections;
}

// Enumerate terminal conflicts. Every projection edge and
// every terminal edge must be essential in the final cover.
struct Conflict{int x,y; Mask hit;};
vector<Conflict> options;
Wide covers[27], incidence[N];
int ctz(Wide p){
    if(uint64_t(p))return countr_zero((uint64_t)p);
    return 64+countr_zero((uint64_t)(p>>64));
}
int pc(Wide p){return popcount((uint64_t)p)+popcount((uint64_t)(p>>64));}
void solve(Mask hit,Mask twice,Wide open,Wide chosen,Cuts cuts){
    ++calls;
    // Two deficient pairs require at least 27 contacts.
    // Every future terminal must hit a previously unhit cell.
    int limit=pc(projections)+pc(chosen)<popcount(hit)?1:2;
    if(singles>limit)return;
    int required=0;
    bool saving=false;
    for(int i=0;i<R;i++)required+=popcount(adj[i])<3;
    for(int i=R;i<N;i++){
        int goal=popcount(par[i])<2?2:3;
        int lack=goal-popcount(adj[i]);
        if(lack>0){
            required+=lack;
            if(singles<limit)saving=true;
        }
    }
    if(required-(limit-singles)*saving>2*(27-popcount(hit)))return;
    if(hit==All){
        leaves++;
        int low=0;
        for(int i=0;i<R;i++)if(popcount(adj[i])<3)return;
        for(int i=R;i<N;i++){
            if(popcount(adj[i])<2)return;
            low+=popcount(adj[i])<3||popcount(par[i])<2;
        }
        if(low>limit)return;
        tested[low]++;
        if(!signs::test())return;
        ++signed_graphs;
        if(!geometry.refuted()){
            ++residual;
            for(auto x:adj)printf("%u ",x);
            puts("");
            fflush(stdout);
        }
        return;
    }
    Wide best=0;
    int minimum=129;
    for(Mask z=All^hit;z;){
        Wide q=open&covers[pop(z)];
        if(!q)return;
        if(pc(q)<minimum){best=q;minimum=pc(q);}
    }
    for(int i=0;i<N;i++){
        int goal=i<R?3:2;
        if(i>=R&&singles==limit&&popcount(par[i])>=2)goal=3;
        if(popcount(adj[i])>=goal)continue;
        Wide q=incidence[i]&open;
        if(popcount(adj[i])+pc(q)<goal)return;
        if(pc(q)<minimum)best=q,minimum=pc(q);
    }
    while(best){
        Wide b=best&-best;
        best-=b;open-=b;
        auto [x,y,c]=options[ctz(b)];if(!(c&~hit))continue;
        Cuts a=cuts;
        if(!essential(a,x,y,c)||!allowed(x,y))continue;
        Mask t=twice|(c&hit);
        bool redundant=false;
        for(Wide f=chosen;f;f&=f-1){
            if((options[ctz(f)].hit&~t)==0){redundant=true;break;}
        }
        if(redundant)continue;
        toggle(x,y);
        solve(hit|c,t,open,chosen|b,a);
        toggle(x,y);
    }
}
void finish(){
    fill_n(adj,K,0);
    for(int i=0;i<R;i++)adj[i]=slots(i)^bit(i);
    for(int i=R;i<N;i++){
        int h=i+B;
        toggle(i,h);
        for(Mask t=par[i];t;){
            int j=pop(t);
            if(!allowed(j,h))return;
            toggle(j,h);
        }
    }
    deletionEffects();
    options.clear();
    fill_n(covers,27,Wide(0));fill_n(incidence,N,Wide(0));
    Mask covered=0;
    int spare[N]{};
    for(int j=1;j<N;j++)for(int i=0;i<j;i++){
        if((par[j]&bit(i))||(adj[j]&bit(i)))continue;
        Mask w=reach[i]&reach[j];
        Cuts a=start;
        if(!w||!essential(a,i,j,w)||!allowed(i,j))continue;
        assert(options.size()<127);
        ++spare[i];++spare[j];covered|=w;
        for(Mask m=w;m;)covers[pop(m)]|=Wide(1)<<options.size();
        incidence[i]|=Wide(1)<<options.size();incidence[j]|=Wide(1)<<options.size();
        options.push_back({i,j,w});
    }
    if(covered!=All)return;
    int low=0;
    for(int i=0;i<N;i++){
        int d=popcount(adj[i])+spare[i];
        if(d<(i<R?3:2))return;
        if(i>=R)low+=d<3||popcount(par[i])<2;
    }
    if(low>2)return;
    solve(0,0,(Wide(1)<<options.size())-1,0,start);
}

void walk(int m);
void inputs(int m,Mask free,Mask raw,Mask k){
    if(raw&&(m==R||priority(k)>=priority(s[m-1]))){
        if(cube[k]==All)k=Full;
        bool thin=popcount(raw)<2;
        if((!thin||singles<2)&&
           (m==R||s[m-1]!=k||thin||
            (popcount(par[m-1])>=2&&par[m-1]<=raw))&&canon(m,k)){
            par[m]=raw;
            s[m]=k;
            reach[m]=cube[k];
            singles+=thin;
            walk(m+1);
            singles-=thin;
        }
    }
    if(k==Full||cube[k]==All)return;
    while(free){
        int i=pop(free);
        Mask now=raw|bit(i);
        if(!(reach[i]&~cube[k]))continue;
        if(i<R&&(raw&(7u<<(3*(i/3)))))continue;
        bool ok=true;
        for(Mask t=raw;t;){
            int j=pop(t);
            Mask q=reach[i];
            for(Mask u=raw^bit(j);u;)q|=reach[pop(u)];
            if(!(reach[j]&~q)){ok=false;break;}
        }
        if(!ok)continue;
        // Common neighbours with each earlier short option must
        // all represent the same ray.
        for(int j=R;j<m;j++){
            Mask c=now&(par[j]|bit(j));
            if(popcount(c)<2)continue;
            if(popcount(c>>R)>=2||(c&bit(j))){ok=false;break;}
            if(c>>R){
                int u=countr_zero(c&~Full);
                for(int g:{7,56,448})if((c&g)&&(par[u]&g))ok=false;
            }
        }
        if(ok)inputs(m,free,now,k|s[i]);
    }
}
void walk(int m){
    ++visits[m];
    if(m==R+4&&visits[m]%50==0)
        fprintf(stderr,"prefix %lld dags %lld graphs %lld signed %lld residual %lld boxes %lld\n",
                visits[m],visits[N],leaves,signed_graphs,residual,boxes);
    if(m==N){finish();return;}
    inputs(m,bit(m)-1,0,0);
}
} // namespace

int main(int argc,char** argv){
    init();
    if(argc==2 && std::string_view(argv[1])=="--gram"){
        // Replay the third pass on adjacency rows from the first two.
        while(scanf("%u",&adj[0])==1){
            for(int i=1;i<K;i++){
                int count=scanf("%u",&adj[i]);
                assert(count==1);
            }
            for(int i=R;i<N;i++)par[i]=adj[i+B]^bit(i);
            Geometry::Box b{};
            geometry.build(b);
            geometry.retry=geometry.gram=true;geometry.steps=0;
            ++extra;
            if(!geometry.test(b,64)){
                ++residual;
                for(auto x:adj)printf("%u ",x);
                puts("");
                fflush(stdout);
            }
        }
        fprintf(stderr,"boxes %lld extra %lld residual %lld\n",boxes,extra,residual);
        return 0;
    }
    assert(argc==1);
    gsize[0]=ng;
    for(int i=0;i<ng;i++)group[0][i]=i;
    walk(R);
    printf("calls %lld leaves %lld tests %lld %lld %lld\n",
           calls,leaves,tested[0],tested[1],tested[2]);
    for(int i=R;i<=N;i++)printf("%d %lld\n",i,visits[i]);
    printf("signed %lld boxes %lld retried %lld extra %lld residual %lld\n",signed_graphs,boxes,retried,extra,residual);
    return 0;
}
