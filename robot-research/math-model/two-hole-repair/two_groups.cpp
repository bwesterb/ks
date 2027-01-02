// 107zzm. Test for two disjoint contact triples in the rows of Y.
#include "dense.hpp"
using namespace std;
#include "large-stars/real_path_signs.hpp"
#include "squared_intervals.hpp"
cosine::Test bounds;
constexpr Mask mask(Mask u){return u&-u;}
#define EACH(i,set) for(auto i=(set);i;i&=i-1)
constexpr int M[]{0,0,1,3,4,6,7,9,11,13,16,18,21,24,26,28,31,33,36,39,42,45,48,51,55};
struct Counts {long long graphs,rows,nodes,candidates,cover_calls,signed_pass,possible,restored,terminal;} stats;
using R=__uint128_t;
int rowfirst(R a){return uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64));}
struct Fixed{
    int n,k;
    Graph g,r{};
    vector<Mask> bases,choices;
    bool iso=false;
    R all,where[24]{};
    struct Group{R rows;Mask tri;};
    vector<Group> groups;
    vector<int> at[128];
    int count[128]{};
    struct Extra {int a,b;R hit;};
    vector<Extra> free_edges;
    void fill(Mask choice,Mask banned){
        Mask opts=0;
        for(auto b:bases)if(!(choice&b)){
            Mask m=b&~banned;
            if(!m)return;
            if(!opts||popcount(m)<popcount(opts))opts=m;
        }
        if(!opts){choices.push_back(choice);return;}
        EACH(u,opts)fill(choice|mask(u),banned|g[first(u)]);
    }
    void test(Mask a,Mask b){
        array<Mask,31> z{};
        copy_n(g.begin(),n,z.begin());
        int top=n;
        Mask used=0;
        for(auto h:{a,b}){
            assert(!(used&h));
            used|=h;
            Mask basis=7u<<top;
            EACH(x,h){
                z[top]=(basis^bit(top))|mask(x);
                z[first(x)]|=bit(top++);
            }
        }
        ++stats.restored;
        if(!bounds.refuted(top,z.data(),12)){
            ++stats.terminal;
            if(stats.terminal<=5){
                cout<<"cover "<<n;
                for(int i=0;i<top;i++)cout<<" "<<z[i];
                cout<<endl;
            }
        }
    }
    Mask common(R left) const{
        Mask combined=bit(n)-1;
        EACH(a,left){
            combined&=choices[rowfirst(a)];
            if(!combined)break;
        }
        return combined;
    }
    int pivot(R a) const{
        int u=rowfirst(a);
        EACH(t,a){int v=rowfirst(t);if(count[v]<count[u])u=v;}
        return u;
    }
    // The chosen triple A covers some rows, including the pivot.
    // The other triple belongs to every remaining row.
    bool check(R a,int depth){
        if(!a||common(a))return false;
        ++stats.cover_calls;
        int start=pivot(a);
        bool checked=false;
        Mask need=0;
        for(int i=0;i<n;++i)if(popcount(g[i])==2)need|=bit(i);
        if(popcount(need)>6||(iso&&(need&7)))return true;
        for(int i:at[start]){
            const auto& A=groups[i];
            R b=a&~A.rows;
            assert(b);
            Mask labels=common(b)&~A.tri;
            if(popcount(labels)<3)continue;
            EACH(x,labels)EACH(y,x&(x-1))EACH(z,y&(y-1)){
                Mask t=mask(x)|mask(y)|mask(z);
                if((choices[start]&t)==t&&t<A.tri)continue;
                if(need&~(A.tri|t))continue;
                R together=where[first(x)]&where[first(y)]&where[first(z)];
                if(!needed(depth,A.rows|together))continue;
                if(!checked){
                    ++stats.candidates;
                    if(!Linear().reduce(g,n))return false;
                    ++stats.signed_pass;
                    if(bounds.refuted(n,g.data(),10))return false;
                    ++stats.possible;checked=true;
                }
                test(A.tri,t);
            }
        }
        return true;
    }
    // Each extra edge must still exclude some row alone.
    R essential[20]{};
    bool needed(int depth,R cover){
        for(int i=0;i<depth;i++){
            R p=essential[i];
            for(int j=0;j<depth;j++)if(j!=i)p&=~essential[j];
            if(!(p&~cover))return false;
        }
        return true;
    }
    R hit[128]{},bad[128]{};
    int number(R x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
    void insert(int x,int y){g[x]^=bit(y);g[y]^=bit(x);}
    void visit(R allow,int depth,R a){
        ++stats.nodes;
        if(!a||common(a)||!needed(depth,0))return;
        Graph close{};
        EACH(i,allow){
            int id=rowfirst(i);
            auto [x,y,t]=free_edges[id];
            if(!(a&t)){allow^=R(1)<<id;continue;}
            if(!close[x]){
                Mask z=bit(x);
                for(int d=0;d<3;d++)z|=neighbours(g,z);
                close[x]=z;
            }
            if(close[x]&bit(y))allow^=R(1)<<id;
        }
        // Optional early signs test on wide branches.
        if(depth>1&&number(allow)>=9&&!Linear().reduce(g,n))return;
        // Try to find three rows pairwise sharing fewer than three labels.
        // No two can use a common triple.
        int cost=999;
        R branch=allow;
        EACH(v,a){
            int i=rowfirst(v);
            R incompatible=bad[i]&(v&(v-1));
            if(!incompatible)continue;
            R vset=hit[i]&allow;
            if(number(vset)>=cost)continue;
            EACH(w,incompatible){
                int j=rowfirst(w);
                R last=bad[j]&(w&(w-1));
                if(!last)continue;
                R wset=vset|(hit[j]&allow);
                if(number(wset)>=cost)continue;
                EACH(x,last){
                    R b=wset|(hit[rowfirst(x)]&allow);
                    int c=number(b);
                    if(!c||depth==M[n]-3*k)return;
                    if(c<cost){cost=c;branch=b;}
                }
            }
        }
        if(cost==999){
            if(!check(a,depth))return;
            if(depth==M[n]-3*k)return;
        }
        // Exclude earlier sibling edges at every deeper level.
        EACH(b,branch){
            int j=rowfirst(b);
            auto [x,y,t]=free_edges[j];
            allow^=R(1)<<j;
            insert(x,y);essential[depth]=t;
            visit(allow,depth+1,a&~t);
            insert(x,y);
        }
    }
    // Keep only extra edges passing signs by themselves.
    void initialise(){
        for(int i=0;i<int(choices.size());++i)for(int j=0;j<i;++j){
            if(popcount(choices[i]&choices[j])<3){
                bad[i]|=R(1)<<j;bad[j]|=R(1)<<i;
            }
        }
        auto candidates=free_edges;
        free_edges.clear();
        for(auto E:candidates){
            auto [x,y,t]=E;
            Mask z=bit(x);
            for(int d=0;d<3;d++)z|=neighbours(g,z);
            if(z&bit(y))continue;
            insert(x,y);bool ok=Linear().reduce(g,n);insert(x,y);
            if(!ok)continue;
            int id=free_edges.size();
            assert(id<128);
            EACH(v,t)hit[rowfirst(v)]|=R(1)<<id;
            free_edges.push_back(E);
        }
        assert(free_edges.size()<128);
        visit((R(1)<<free_edges.size())-1,0,all);
    }
    void run(const Graph& z,int h,int order){
        g=z;n=order;k=h;
        iso=g[0]==6&&g[1]==5&&g[2]==3;
        for(int i=0;i<n;i++)r[i]=popcount(g[i])/2;
        for(int i=0;i<n;i++){
            if(int(r[i])>k-9)return;
            EACH(u,g[i]&(bit(i)-1)){
                int j=first(u);
                Mask m=g[i]&g[j]&(bit(j)-1);
                if(!m)continue;
                bases.push_back(m|bit(i)|bit(j));
                if(int(r[i]+r[j]+r[first(m)])>k-5)return;
            }
        }
        assert(bases.size()==size_t(k));
        fill(0,0);stats.rows+=choices.size();
        assert(!choices.empty()&&choices.size()<=128);
        all=~R(0)>>(128-choices.size());
        for(int i=0;i<int(choices.size());i++)EACH(s,choices[i])where[first(s)]|=R(1)<<i;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            R pair=where[i]&where[j];
            if(!pair)continue;
            if(int(r[i]+r[j])<=k-7)free_edges.push_back({i,j,pair});
            for(int l=0;l<j;l++){
                R tri=pair&where[l];
                if(!tri)continue;
                EACH(a,tri){int w=rowfirst(a);at[w].push_back(groups.size());++count[w];}
                groups.push_back({tri,bit(i)|bit(j)|bit(l)});
            }
        }
        ++stats.graphs;
        initialise();
    }
};

int n,k,t;
set<Graph> stages[19];
#include "dual.hpp"

void extend(const Graph& g,int stop,int slack){
    if(k>=stop)return;
    Graph far{};
    int m=min({24,k+1+slack,n+3});
    for(int i=0;i<m;i++){
        Mask z=bit(i);
        for(int d=0;d<3;d++)z|=neighbours(g,z);
        far[i]=(bit(i)-1)&~z;
    }
    for(int i=2;i<m;i++)EACH(s,far[i]){
        int j=first(s);
        EACH(y,far[j]&far[i]){
            int x=first(y);
            Mask b=bit(x)|bit(i)|bit(j);
            int next=n+popcount(b&~(bit(n)-1));
            if(i>=next||M[next]<3*(k+1))continue;
            Graph h=g;
            EACH(z,b)h[first(z)]|=b^mask(z);
            stages[k+1].insert(key(h,next));
        }
    }
}

int main(int argc,char** argv){
    assert(argc<=2);
    string mode=argc==1?"standard":argv[1];
    bool roots=mode=="roots",sixteen=roots||mode=="sixteen";
    assert(sixteen||mode=="standard");
    int stop=sixteen?14:18,slack=sixteen?10:9;
    k=12;t=sixteen?16:20;
    Dual().run(18,12+slack);
    for(k=12;k<=stop;k++){
        stats={};
        long long signed_count=0;
        for(auto& g:stages[k]){
            n=0;while(n<24&&g[n])++n;
            assert(n<=24&&3*k<=M[n]);
            if(!Linear().reduce(g,n))continue;
            ++signed_count;
            extend(g,stop,slack);
            if(roots&&k==14){
                cout<<n<<" "<<k;
                for(int i=0;i<n;++i)cout<<" "<<g[i];
                cout<<"\n";
            }else if(k>=(sixteen?14:15)){
                Fixed().run(g,k,n);
                if(signed_count%5000==0)
                    cerr<<"progress "<<signed_count<<" "<<stats.nodes<<" "<<stats.terminal<<endl;
            }
        }
        auto [a,b,c,d,p,f,h,i,j]=stats;
        cerr<<k<<" "<<stages[k].size()<<" "<<signed_count<<" "<<a<<" "<<b<<" "<<c<<" "<<d
            <<" "<<p<<" "<<f<<" "<<h<<" "<<i<<" "<<j<<endl;
        assert(!j);
        stages[k].clear();
    }
}
