// Three labels, each in two pairs. See 056by11.
// Vertices 0..11 are paired leaves (four per label), 12..20 form
// the three full rows, 21..23 are the labels and 24 is the pole.
// Bit 2*l+s records a blocker on side s of leaf l. An S is a
// bitset of the 64 possible assignments of the six pair contexts.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <cassert>
#include <cstdint>
#include <cstdio>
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
template<class F> void each(M t,F f){for(;t;t&=t-1)f(fst(t));}
S chosen[12];
int form;
int axis(int g){return g*(1+3*form);}
int dir(int g,int h){int d=(axis(h)-axis(g)+12)%12;assert(d&&d!=6);return d<6?1:-1;}
M demand(int i,int s){return b(2*i+s);}
constexpr M all=b(24)-1;
struct Row{
    Trio hit{},cells{};
    M side=0,used=0;
    int cost=0;
    S alive[3]{},ok=0,few=0,full=0;
    bool build(Trio tags){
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
        Row r;if(r.build(tags))pool.push_back(r);
    }
    stable_sort(pool.begin(),pool.end(),[](auto&a,auto&d){return a.cost>d.cost;});
    fprintf(stderr,"form %d rows %zu\n",form,pool.size());
}
// A retained plus in grid entry ij means that the positive leaf
// of pair i meets the negative leaf of pair j. In the obtuse case
// reverse the second direction before applying this convention.
vector<M> crosses(){
    vector<M> list;
    for(int key=0;key<81;key++){
        int v[4];
        for(int i=0,a=key;i<4;i++,a/=3)v[i]=a%3-1;
        bool ok=true;
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j&&v[i]&&v[j])
            if(i/2<=j/2&&i%2>=j%2&&v[i]>=v[j])ok=false;
        if(!ok)continue;
        M mask=0;
        for(int t=0;t<4;t++)if(v[t]){
            int l=2*(t/2)+(v[t]<0),r=2*(t%2)+(v[t]>0);
            if(form)r=3-r;
            mask|=b(4*l+r);
        }
        list.push_back(mask);
    }
    sort(list.begin(),list.end());
    assert(list.size()==20&&adjacent_find(list.begin(),list.end())==list.end());
    return list;
}
struct Stats{
    long long cross=0,rows=0,ok=0,pre=0,combs=0,filtered=0;
    void print(int d)const{
        printf("%d %d %lld %lld %lld %lld %lld %lld\n",form,d,cross,rows,ok,pre,combs,filtered);
    }
} stats[10];
struct Audit {
    using G=array<M,25>;
    G g{};
    long long entered=0,tested=0,left=0,hard=0;
    static void link(G&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
    void add(int i,int j){link(g,i,j);}
    void make(const Adj& edges,const Row* const* t){
        g.fill(0);
        for(int i=0;i<12;i++){
            add(i,i^1);add(i,21+i/4);
            each(edges[i],[&](int j){add(i,j);});
        }
        for(int j=0;j<3;j++){
            add(21+j,24);
            for(int i=0;i<3;i++){
                int a=12+3*j+i;
                add(a,12+3*j+(i+1)%3);each(t[j]->hit[i],[&](int p){add(a,p);});
            }
        }
    }
    static M context(int i){return i<12?3u<<(i&~1):7u<<(i-i%3);}
    set<pair<int,G>> cache;
    int checked=0;
    // Only equality of the complete adjacency masks justifies reuse.
    bool fresh(const G&g,int n){
        int id[25]{},color[25]{},h[25]{};
        array<array<int,25>,25> score{};
        for(int i=0;i<n;i++)id[i]=i;
        int groups=1;
        while(groups<n){
            for(int i=0;i<n;i++){
                score[i].fill(0);
                each(g[i],[&](int j){++score[i][color[j]];});
            }
            sort(id,id+n,[&](int i,int j){
                if(color[i]!=color[j])return color[i]<color[j];
                if(score[i]!=score[j])return score[i]<score[j];
                return i<j;
            });
            int q=1;h[id[0]]=0;
            for(int i=1;i<n;i++){
                int u=id[i-1],v=id[i];
                q+=color[u]!=color[v]||score[u]!=score[v];
                h[v]=q-1;
            }
            if(q==groups)break;
            copy(h,h+n,color);groups=q;
        }
        G k{};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(g[id[i]]&b(id[j]))k[i]|=b(j);
        return cache.emplace(n,k).second;
    }
    // At most one repeated occurrence can resolve a square.
    void check(const G&adj,int n){
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            M t=adj[i]&adj[j];
            if(!(t&(t-1)))continue;
            if(n<25)return;
            auto glue=[&](int a,int d){
                if(a<d)swap(a,d);
                if(a>=21||a<12||g[a]&b(d))return;
                for(M q=context(a);q;q&=q-1)if(g[fst(q)]&context(d))return;
                auto image=[&](int i){return i==a?d:i-(i>a);};
                G f{};
                for(int p=0;p<n;p++)each(g[p]&(b(p)-1),[&](int q){link(f,image(p),image(q));});
                check(f,n-1);
            };
            glue(i,j);glue(fst(t),fst(t&(t-1)));return;
        }
        ++tested; if(!fresh(adj,n))return; ++checked;
        static cosine::Test tst;
        if(tst.refuted(n,adj.data(),1))return;
        ++hard;
        for(int depth:{8,34,64})if(tst.refuted(n,adj.data(),depth))return;
        fprintf(stderr,"left %d",n);for(int i=0;i<n;++i)fprintf(stderr," %u",adj[i]);fprintf(stderr,"\n");
        ++left;
    }
    M cover[27]{},options[27]{},pairmask[3]{},usingSlot[9]{};
    int a[27]{},d[27]{},p[27]{};
    void prepare(){
        int edge=0;
        for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){
            int t=x+3*y+9*z;
            usingSlot[x]|=b(t);usingSlot[3+y]|=b(t);usingSlot[6+z]|=b(t);
        }
        for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(i/3!=j/3){
            a[edge]=i;d[edge]=j;p[edge]=3-i/3-j/3;pairmask[p[edge]]|=b(edge);
            cover[edge]=usingSlot[i]&usingSlot[j];
            each(cover[edge],[&](int t){options[t]|=b(edge);});
            ++edge;
        }
        assert(edge==27);
    }
    // A bit of live is a choice on the three rows which still
    // extends over the pairs. A bit of fixedFree avoids all
    // contacts already inserted between rows.
    void visit(M live,M fixedFree,M edges,M unused,M need,int count,int minimum,const M* certs,int n){
        for(int t=0;t<n;t++)if(!(certs[t]&fixedFree))return;
        if(!live){
            if(need||count<minimum)return;
            ++entered;
            each(edges,[&](int e){add(12+a[e],12+d[e]);});
            check(g,25);
            each(edges,[&](int e){g[12+a[e]]^=b(12+d[e]);g[12+d[e]]^=b(12+a[e]);});
            return;
        }
        if(!unused)return;
        M ask=0;int least=4;
        for(M q=live;q;q&=q-1){
            M v=options[fst(q)]&unused;int k=pop(v);if(!k)return;
            if(k<least)ask=v,least=k;
        }
        for(;ask;ask&=ask-1){
            int e=fst(ask);unused&=~b(e);
            visit(live&~cover[e],fixedFree&~cover[e],edges|b(e),unused&~pairmask[p[e]],
                  need&~(b(a[e])|b(d[e])),count+1,minimum,certs,n);
        }
    }
    void run(const Adj& edges,const Row* const* t,int c,S ok,const S* bad,M side){
        make(edges,t);
        M live=0,need=0,certs[28]{};int n=c;
        for(int i=0;i<3;i++){
            side|=t[i]->side;
            for(int j=0;j<3;j++)if(!t[i]->hit[j])need|=b(3*i+j);
        }
        for(int k=0;k<27;k++){
            int slot[3]={k%3,k/3%3,k/9};
            S on[3];for(int i=0;i<3;i++)on[i]=t[i]->alive[slot[i]];
            S sel=on[0]&on[1]&on[2];
            if(sel&ok)live|=b(k);
            for(int i=0;i<c;i++)if(sel&bad[i])certs[i]|=b(k);
            int h=c;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(M s=t[i]->hit[j];s;s&=s-1,++h){
                if(j!=slot[i])continue;
                int l=fst(s);
                S allow=ok&on[(i+1)%3]&on[(i+2)%3]&chosen[l];
                for(M q=t[i]->hit[j]^b(l);q;q&=q-1)allow&=~chosen[fst(q)];
                if(allow)certs[h]|=b(k);
            }
            n=h;
        }
        visit(live,b(27)-1,0,b(27)-1,need,n,side==all?9:20,certs,n);
    }
} audit;
struct Solver{
    Adj cross{},g{};

    M side=0;
    S ok=~S(0),bad[9]{};
    int c=0;
    vector<int> rows;
    void add(int i,int j,M t){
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
            auto image=[&](int l){return ((rot+(rev?2-l/4:l/4))%3)*4+(flip?3-l%4:l%4);};
            for(int i=0;i<12;i++)each(cross[i],[&](int j){alt[image(i)]|=b(image(j));});
            if(alt<cross)return false;
        }
        return true;
    }
    bool good(){
        if(pop(side)<4||!canonical())return false;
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
    // Cost of a repair is missing support at a common pair and side.
    static bool repairs(M absent){
        if(!absent)return true;
        int i=fst(absent);
        return !(absent&~(b(i)|b(i^2)));
    }
    void test(int i,int j,int k){
        auto& st=stats[c];
        ++st.filtered;
        const Row* rows[]={&pool[i],&pool[j],&pool[k]};
        audit.run(cross,rows,c,ok,bad,side);
    }
    // Try sorted row triples. Search a list for a forced condition
    // on the third row, or two lists whose union must contain it.
    void combine(){
        auto& st=stats[c];
        int n=rows.size();
        auto help=[&](int i){return pop(pool[i].side&~side);};
        sort(rows.begin(),rows.end(),[&](int i,int j){
            return help(i)!=help(j)?help(i)>help(j):i<j;
        });
        vector<int> cover[24],low[64],empty[64];
        for(int i=0;i<n;i++){
            const Row& r=pool[rows[i]];
            each(r.side&~side,[&](int d){cover[d].push_back(i);});
            for(S p=ok&r.few;p;p&=p-1)low[first(p)].push_back(i);
            for(S p=ok&~r.ok;p;p&=p-1)empty[first(p)].push_back(i);
        }
        for(int i=0;i<n;i++){
            auto& a=pool[rows[i]];
            M given=side|a.side;
            int lim=22-pop(given);
            if(2*help(rows[i])<lim)break;
            for(int j=i;j<n;j++){
                auto& d=pool[rows[j]];
                int h=help(rows[j]);if(2*h<lim)break;
                M deficit=all&~(given|d.side);
                int demand=pop(deficit)-2;
                if(demand>h)continue;
                ++st.pre;
                S mustlow=ok&~(a.few|d.few),mustempty=mustlow&(a.full|d.full);
                auto add=[&](int k){
                    auto& r=pool[rows[k]];
                    if((mustlow&~r.few)||(mustempty&r.ok))return;
                    M left=deficit&~r.side;
                    if(!repairs(left))return;
                    if(left&&c+a.cost+d.cost+r.cost+3<20)return;

                    if(ok&((a.few&a.ok&~d.few&~r.few&(d.full|r.full))|
                           (d.few&d.ok&~a.few&~r.few&(a.full|r.full))))return;
                    ++st.combs;
                    S possible=a.ok&d.ok&r.ok;
                    for(int z=0;z<c;z++)if(!(possible&bad[z]))return;
                    auto hit=[&](const Row& x,S allow){
                        for(M v:x.hit)for(M t=v;t;t&=t-1){
                            int l=fst(t);S cand=allow&chosen[l];
                            for(M u=v^b(l);u;u&=u-1)cand&=~chosen[fst(u)];
                            if(!cand)return false;
                        }
                        return true;
                    };
                    if(!hit(a,ok&d.ok&r.ok)||!hit(d,ok&a.ok&r.ok)||!hit(r,ok&a.ok&d.ok))return;
                    test(rows[i],rows[j],rows[k]);
                };
                const vector<int>* best=nullptr;
                size_t len=n;
                S any=mustempty?mustempty:mustlow;
                auto& list=mustempty?empty:low;
                for(S t=any;t;t&=t-1)if(list[first(t)].size()<len){
                    best=&list[first(t)];len=best->size();
                    if(!len)break;
                }
                if(len==0)continue;
                auto scan=[&](const vector<int>& v,M avoid=0){
                    for(auto it=lower_bound(v.begin(),v.end(),j);it!=v.end();++it){
                        if(help(rows[*it])<demand)break;
                        if(!(pool[rows[*it]].side&avoid))add(*it);
                    }
                };
                if(best)scan(*best);
                else if(!repairs(deficit)){
                    int p=fst(deficit);
                    each(deficit,[&](int x){if(cover[x].size()<cover[p].size())p=x;});
                    M z=deficit&~(b(p)|b(p^2));int r=fst(z);
                    each(z,[&](int x){if(cover[x].size()<cover[r].size())r=x;});
                    scan(cover[p]);scan(cover[r],b(p));
                }else for(int k=j;k<n;k++)add(k);
            }
        }
    }
    void run(){
        if(!good())return;
        auto& st=stats[c];++st.cross;
        M total=side;
        for(int i=0;i<(int)pool.size();i++){
            auto& r=pool[i];
            if(pop(side|r.side)+12<22)continue;
            if(allowed(r))rows.push_back(i),total|=r.side;
        }
        if(pop(total)<22)return;
        st.rows+=rows.size();++st.ok;
        combine();
    }
};
int main(){
    for(int t=0;t<64;t++)for(int p=0;p<6;p++)chosen[2*p+((t>>p)&1)]|=sb(t);
    for(form=0;form<2;form++){
        rowgen();
        audit=Audit{};audit.prepare();
        fill(stats,stats+10,Stats{});
        auto list=crosses();
        for(M a:list)for(M d:list)for(M e:list){
            Solver s{};
            s.add(0,1,a);s.add(1,2,d);
            if(form)s.add(2,0,e);else s.add(0,2,e);
            s.run();
        }
        for(int i=0;i<=9;i++)stats[i].print(i);
        printf("form %d covers %lld square-free %lld distinct %d deeper %lld left %lld\n",
               form,audit.entered,audit.tested,audit.checked,audit.hard,audit.left);
        fflush(stdout);
        if(audit.left)return 1;
    }
}
