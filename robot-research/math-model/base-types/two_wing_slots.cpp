// See 056bp6. Enumerate degree sum 40 for the eight rows outside
// two wings. No coordinates or interval tests are used.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Mask=unsigned;
using Edges=__uint128_t;
constexpr Mask b(int i){return Mask(1)<<i;}
constexpr Edges ebit(int i){return Edges(1)<<i;}
int pop(Mask s){return __builtin_popcount(s);}
int sizee(Edges x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int low(Edges x){return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int first(Mask s){return __builtin_ctz(s);}
template<class F> void each(Mask s,F f){for(;s;s&=s-1)f(first(s));}
// Each wing may provide no anchor or one anchor at either mate.
constexpr int forms[]={0,1,2,4,8,5,6,9,10};
int A,M,P,Q;
struct Stats{long long bare=0,labels=0,search=0,nodes=0,answers=0;} stats;
struct Skeleton{
    int pure[8]{},nb[8]{},mask[8]{},out[8]{},inc[8]{};
    bool blocked[8][8]{};
    int sum[4]{};
};
struct Trial {
    Skeleton x;
    int n=0,row[16],need[16]{},label[16]{};
    Mask opts[8]{}, targets[8]{}, wing[4]{};
    int E=0,I[120],J[120];
    Edges cell[120]{},at[16]{},pairs[16][16]{};
    vector<Edges> clauses;
    bool possible(int i,int j)const{
        int u=row[i],v=row[j];
        return u!=v && !x.blocked[u][v];
    }
    // Give numbers to the sixteen slots other than low slots.
    // Each needs one further contact if anchored or a target,
    // two further contacts otherwise.
    void form(){
        for(int r=0;r<8;++r){
            auto add=[&](int h,int d){
                row[n]=r;label[n]=h;
                if(h)wing[first(h)]|=b(n);
                opts[r]|=b(n);need[n]=d;++n;
            };
            each(x.mask[r],[&](int h){add(b(h),1);});
            if(r<P)for(int j=0;j<Q;++j)if(x.pure[r]&b(j))x.blocked[r][P+j]=x.blocked[P+j][r]=true;
            int k=3-pop(x.mask[r])-x.out[r];
            if(r>=P&&r<P+Q)for(int i=0;i<P;++i)if(x.pure[i]&b(r-P)){
                targets[i]|=b(n);add(0,1);--k;
            }
            assert(k>=0);while(k--)add(0,2);
        }
        for(int i=P+Q;i<8;i+=2)x.blocked[i][i+1]=x.blocked[i+1][i]=true;
        assert(n==16);
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(possible(i,j)){
            I[E]=i;J[E]=j;
            for(int f=0;f<=E;++f)if(row[I[f]]==row[i]&&row[J[f]]==row[j]){
                cell[f]|=ebit(E);cell[E]|=ebit(f);
            }
            at[i]|=ebit(E);at[j]|=ebit(E);
            pairs[i][j]=pairs[j][i]=ebit(E++);
        }
    }
    // Choose in the Q rows, then one nonlow slot per mutual pair.
    // Only the P rows with all targets chosen still need a nonlow
    // slot. Keep choices not blocking both mates of a wing.
    bool generate(int r,Mask chosen=0,Edges hit=0){
        Mask available=0;int next=r+1;
        if(r==8+P){
            if(!hit)return false;
            clauses.push_back(hit);return true;
        }
        if(r<8){
            available=opts[r];
            if(r>=P+Q){available|=opts[r+1];++next;}
        }else {
            int k=r-8;
            if((targets[k]&chosen)!=targets[k])return generate(next,chosen,hit);
            available=opts[k];
        }
        for(Mask t=available;t;t&=t-1){
            int i=first(t);
            if(label[i]&&(chosen&wing[first(label[i])^1]))continue;
            Edges add=hit;
            each(chosen,[&](int j){add|=pairs[i][j];});
            if(!generate(next,chosen|b(i),add))return false;
        }
        return true;
    }
    // Meet both the slot degrees and all clauses forbidding the
    // choices above. At most one edge per pair of rows.
    bool visit(Edges free,Edges placed){
        ++stats.nodes;
        Edges ask=0;int few=121;
        for(int i=0;i<n;++i)if(!need[i])free&=~at[i];
        for(int i=0;i<n;++i)if(need[i]){
            Edges q=at[i]&free;int k=sizee(q);if(k<need[i])return false;
            if(k<few){few=k;ask=q;}
        }
        for(auto c:clauses)if(!(c&placed)){
            int k=sizee(c&free);if(!k)return false;
            if(k<few){few=k;ask=c&free;}
        }
        if(!ask)return true;
        for(;ask;ask&=ask-1){
            int e=low(ask),i=I[e],j=J[e];
            --need[i];--need[j];free&=~ebit(e);
            if(visit(free&~cell[e],placed|ebit(e)))return true;
            ++need[i];++need[j];
        }
        return false;
    }
    bool run(){
        form();
        if(!generate(P))return false;
        sort(clauses.begin(),clauses.end(),[](auto a,auto b){return sizee(a)<sizee(b);});
        ++stats.search;
        return visit(ebit(E)-1,0);
    }
};
// Assign the anchors. Among rows containing low slots each mate
// can occur at most once.
void decorate(Skeleton& x,int r,int a,Mask marks){
    if(r==8){
        if(a!=A)return;
        for(int d:x.sum)if(!d||d>5)return;
        if(min(x.sum[0],x.sum[1])==1&&min(x.sum[2],x.sum[3])==1)return;

        ++stats.labels;
        Trial t{};t.x=x;
        if(t.run()){
            ++stats.answers;
            if(stats.answers<=3){
                for(auto m:x.mask)printf("%X",m);
                printf(" pure");for(int i=0;i<P;i++)printf(" %X",x.pure[i]);printf("\n");
            }
        }
        return;
    }
    for(int h:forms){
        if(a+pop(h)>A||a+pop(h)+2*(7-r)<A)continue;
        if(x.out[r]&&(h&marks))continue;
        if(pop(h)+x.out[r]+x.inc[r]>3)continue;
        if(r<P&&r&&x.pure[r]==x.pure[r-1]&&h<x.mask[r-1])continue;
        if(P<=r&&r<P+Q){
            bool ok=true;
            for(int j=0;j<r;j++)
                if(j>=P&&x.nb[r]==x.nb[j]&&h<x.mask[j])ok=false;
            if(!ok)continue;
        }
        if(r>=P+Q&&(r&1)&&h<x.mask[r-1])continue;
        x.mask[r]=h;
        each(h,[&](int i){x.sum[i]++;});
        decorate(x,r+1,a+pop(h),x.out[r]?marks|h:marks);
        each(h,[&](int i){x.sum[i]--;});
    }
}
// P rows with outgoing arrows first, Q rows without low slots
// next, then the mutual pairs. Enumerate the arrow incidences
// from P to Q up to row and column permutations.
void bare(int r,int left,int last,Skeleton& x){
    if(r==P){
        if(left)return;
        int pi[8];for(int j=0;j<Q;++j)pi[j]=j;
        do{
            vector<int> h(P);
            for(int i=0;i<P;++i)for(int j=0;j<Q;++j)if(x.pure[i]&b(pi[j]))h[i]|=b(j);
            sort(h.begin(),h.end());
            if(lexicographical_compare(h.begin(),h.end(),x.pure,x.pure+P))return;
        }while(next_permutation(pi,pi+Q));
        for(int j=P;j<P+Q;++j){
            x.nb[j]=0;for(int i=0;i<P;++i)if(x.pure[i]&b(j-P))x.nb[j]|=b(i);
            x.inc[j]=pop(x.nb[j]);if(x.inc[j]>3)return;
        }
        for(int i=P+Q;i<8;++i)x.out[i]=1;
        ++stats.bare;
        decorate(x,0,0,0);
        return;
    }
    for(int k=last;k<int(b(Q));++k){
        int l=pop(k);if(l>3||l>left)continue;
        x.pure[r]=k;x.out[r]=l;bare(r+1,left-l,k,x);
    }
}
int main(){
    // Check both the hand inequality and the four equality cases.
    int trials=0;
    for(int L=8;L<=24;++L)for(M=0;M<=4;++M)for(P=0;P+2*M<=8;++P)
    for(A=7;A<=16;++A){
        Q=8-2*M-P;
        int other=L-2*M;
        if(other<P||other>min({3*P,3*Q,P*Q}))continue;
        if(2*L-2*M+A>24||A+L+4*M+3*P>28)continue;
        assert(L==8);
        if(A%2)continue;
        ++trials;
        Skeleton x{};stats=Stats{};
        bare(0,other,1,x);
        printf("A=%d M=%d P=%d bare=%lld labels=%lld search=%lld nodes=%lld answers=%lld\n",
               A,M,P,stats.bare,stats.labels,stats.search,stats.nodes,stats.answers);
        assert(!stats.answers);
    }
    assert(trials==4);
}
