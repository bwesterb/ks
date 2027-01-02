// 107zzl. The Y remaining after removing selected exceptional bases.
#include "dense.hpp"
using namespace std;
#include "large-stars/real_path_signs.hpp"
#include "squared_intervals.hpp"
cosine::Test bounds;
long long tested,possible;
constexpr Mask mask(Mask u){return u&-u;}
#define EACH(i,set) for(Mask i=(set);i;i&=i-1)
constexpr int M[]{0,0,1,3,4,6,7,9,11,13,16,18,21,24,26,28,31,33,36,39,42,45};

int n,k,e,t;
long long bare,sgn,nodes,term,rows;
bool seen[1<<21];
vector<Mask> killed;
// Four groups. Block rows by adding an extra edge or assigning a group.
struct Search {
    Graph g{},r{};
    vector<Mask>bases,v[22];
    int cap; Mask chosen[4]{};
    set<Graph> impossible;
    void fill(Mask choice,Mask banned){
        Mask opts=0;
        for(auto b:bases)if(!(choice&b)){
            Mask m=b&~banned;
            if(!m)return;
            if(!opts||popcount(m)<popcount(opts))opts=m;
        }
        if(!opts){v[0].push_back(choice);return;}
        EACH(u,opts)fill(choice|mask(u),banned|g[first(u)]);
    }
    void descend(int h,Mask hit) {
        v[h+1].clear();
        for(Mask z:v[h])if((z&hit)!=hit)v[h+1].push_back(z);
    }
    // h choices made, p of them triples. Only unused labels survive.
    void dfs(int h,int p,Mask labels,Graph allow){
        ++nodes;
        if(v[h].empty()){
            ++tested;
            if(impossible.contains(g))return;
            if(bounds.refuted(n,g.data(),8)){impossible.insert(g);return;}
            array<Mask,31> final{};
            copy_n(g.begin(),n,final.begin());
            int end=n;
            for(int j=0;j<p;++j){
                Mask a=7u<<end;
                EACH(x,chosen[j]){
                    final[end]=(a^bit(end))|mask(x);
                    final[first(x)]|=bit(end);
                    ++end;
                }
            }
            if(bounds.refuted(end,final.data(),8))return;
            ++term;
            if(term<=10){
                cout<<"cover "<<n<<" "<<p<<" "<<h<<" "<<labels;
                for(int i=0;i<end;++i)cout<<" "<<final[i];
                cout<<endl;
            }
            return;
        }
        bool edge=h-p<cap;
        if(edge)for(int i=0;i<n;++i){
            Mask z=g[i];
            z|=neighbours(g,z);
            allow[i]&=~(z|neighbours(g,z));
        }
        Mask best=0;
        int cost=100000;
        for(auto row:v[h]){
            int cnt=0;
            if(edge)EACH(a,row)cnt+=popcount(allow[first(a)]&row);
            if(cnt>=cost)continue;
            if(p<e)EACH(a,row&labels)EACH(b,a&(a-1))EACH(c,b&(b-1)){
                if(!seen[mask(a)|mask(b)|mask(c)])++cnt;
            }
            if(!cnt)return;
            if(cnt<cost){best=row;cost=cnt;}
            if(cost==1)break;
        }
        assert(best);
        if(edge)EACH(a,best)EACH(b,best&allow[first(a)]){
            int x=first(a),y=first(b);
            allow[x]^=bit(y);
            g[x]^=bit(y);g[y]^=bit(x);
            if(Linear().reduce(g,n)){
                descend(h,bit(x)|bit(y));
                dfs(h+1,p,labels,allow);
            }
            g[x]^=bit(y);g[y]^=bit(x);
        }
        auto lev=killed.size();
        if(p<e)EACH(a,best&labels)EACH(b,a&(a-1))EACH(c,b&(b-1)){
            Mask group=mask(a)|mask(b)|mask(c);
            if(seen[group])continue;
            descend(h,group);
            Graph next=allow;
            EACH(x,group)next[first(x)]&=~group;
            chosen[p]=group;
            dfs(h+1,p+1,labels^group,next);
            killed.push_back(group);seen[group]=true;
        }
        while(killed.size()>lev){seen[killed.back()]=false;killed.pop_back();}
    }
    void run(const Graph& z){
        g=z;++bare;
        if(!Linear().reduce(g,n))return;
        ++sgn;
        if(bounds.refuted(n,g.data(),8))return;
        ++possible;
        Mask labels=bit(n)-1;
        for(int i=0;i<n;++i)r[i]=popcount(g[i])/2;
        for(int i=0;i<n;++i){
            if(int(r[i])>max(3,t-11))return;
            EACH(u,g[i]&(bit(i)-1)){
                int j=first(u);
                Mask m=g[i]&g[j]&(bit(j)-1);
                if(!m)continue;
                bases.push_back(m|bit(i)|bit(j));
                if(int(r[i]+r[j]+r[first(m)])>max(7,t-7))return;
            }
        }
        assert(bases.size()==size_t(k));
        fill(0,0);rows+=v[0].size();
        sort(v[0].begin(),v[0].end(),[](Mask a,Mask b){return popcount(a)<popcount(b);});
        Graph allow{};
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(int(r[i]+r[j])<=t-9)allow[i]|=bit(j);
        cap=M[n]-3*k;
        assert(0<=cap&&cap+e<22);
        dfs(0,0,labels,allow);
    }
};

set<Graph> stages[16];
// The graph adj is on bases, its maximal cliques of size at least
// two being shared rays. The cliques are stored separately in inc.
struct Dual {
    vector<set<Graph>> part;
    Graph adj{};
    Mask counts[16]{},inc[22]{};
    int used=0,attached=0;
    int lower,upper;
    void finish(){
        Graph g{};
        Mask bases[16]{};
        int next=0;
        for(int i=0;i<attached;++i){
            EACH(u,inc[i])bases[first(u)]|=bit(next);
            ++next;
        }
        for(int i=0;i<k;++i){
            assert(popcount(bases[i])==int(counts[i]));
            while(popcount(bases[i])<3)bases[i]|=bit(next++);
            EACH(z,bases[i])g[first(z)]|=bases[i]^mask(z);
        }
        assert(next==n);
        stages[k].insert(key(g,n));
    }

    void form(Mask set,int size,Mask avail,int rem,int s,const Graph& far){
        if(rem==0){
            int live=used+popcount(set&~(bit(used)-1));
            if(set>=bit(live))return;
            int old=used;
            used=live;
            inc[attached++]=set;
            EACH(a,set){
                adj[first(a)]|=set^mask(a);
                ++counts[first(a)];
            }
            visit(s+size-1,size);
            EACH(a,set){
                adj[first(a)]^=set^mask(a);
                --counts[first(a)];
            }
            --attached;used=old;
            return;
        }
        while(popcount(avail)>=rem){
            int i=first(avail);avail&=avail-1;
            form(set|bit(i),size,avail&far[i],rem-1,s,far);
        }
    }

    void visit(int s,int maxSize){
        if(!part[s].insert(key(adj,k)).second)return;
        if(s>=lower){
            n=3*k-s;
            finish();
        }
        if(s==upper)return;
        Graph far{};
        for(int i=0;i<k;++i){
            Mask z=bit(i);
            for(int d=0;d<3;++d)z|=neighbours(adj,z);
            far[i]=~z;
        }
        for(int q=min(maxSize,upper+1-s);q>=2;--q){
            Mask live=0;
            for(int i=0;i<min(k,used+q);++i)
                if(counts[i]<3&&popcount(adj[i])+q-1<=max(4,t-10))live|=bit(i);
            form(0,q,live,q,s,far);
        }
    }
    void run(int lo,int hi){
        lower=3*k-hi;upper=3*k-lo;
        part.resize(upper+1);
        visit(0,max(3,t-11));
        for(int s=lower;s<=upper;++s)cerr<<3*k-s<<" "<<part[s].size()<<endl;
    }
};


int isolated=0,plastic=0;
// Three groups. Enumerate extra edges, then cover the surviving rows.
struct Counts {long long graphs,rows,nodes,signed_pass,zeroes,calls,possible,checked,terminal;} stats;
using R=uint64_t;
struct Fixed{
    int n,k;
    Graph g,r{};
    vector<Mask> bases,choices;
    bool iso=false,cubic=false;
    R all,where[24]{};
    struct Group{R rows;Mask tri;};
    vector<Group> groups;
    vector<int> at[64];
    int count[64]{};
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
    void test(const Group& a,const Group& b,const Group& c){
        array<Mask,31> z{};
        copy_n(g.begin(),n,z.begin());
        int top=n;
        Mask used=0;
        for(auto h:{a.tri,b.tri,c.tri}){
            assert(!(used&h));
            used|=h;
            Mask basis=7u<<top;
            EACH(x,h){
                z[top]=(basis^bit(top))|mask(x);
                z[first(x)]|=bit(top++);
            }
        }
        ++stats.checked;
        if(!bounds.refuted(top,z.data(),8)){
            ++stats.terminal;
            if(stats.terminal<=5){
                cout<<"cover "<<n;
                for(int i=0;i<top;i++)cout<<" "<<z[i];
                cout<<endl;
            }
        }
    }
    // A group through a full row must leave no forced one when
    // deleting the other two exceptional bases.
    bool admissible(R left) const{
        for(int i=0;i<n;i++)if(!(left&~where[i]))return false;
        return true;
    }
    int pivot(R a) const{
        int u=countr_zero(a);
        EACH(t,a){int v=countr_zero(t);if(count[v]<count[u])u=v;}
        return u;
    }
    bool check(R a){
        int num=0;
        for(int i=0;i<n;i++)if(!(a&where[i])){
            if((++num>1)||n<20)return false;

        }
        ++stats.zeroes;

        int start=pivot(a);
        bool checked=false;
        for(int i:at[start]){
            const auto& A=groups[i];
            R b=a&~A.rows;
            if(!admissible(b))continue;
            int y=pivot(b);
            for(int j:at[y]){
                const auto& B=groups[j];
                if(j<i&&(B.rows&(R(1)<<start)))continue;
                R c=b&~B.rows;
                if((A.tri&B.tri)||!c)continue;
                int z=pivot(c);
                for(int h:at[z]){
                    const auto& C=groups[h];
                    if(c&~C.rows)continue;
                    if(h<i&&(C.rows&(R(1)<<start)))continue;
                    if(h<j&&(C.rows&(R(1)<<y)))continue;
                    if((A.tri|B.tri)&C.tri)continue;
                    if(!admissible(a&~B.rows)||!admissible(a&~C.rows))continue;
                    if(!checked){
                        ++stats.calls;
                        if(bounds.refuted(n,g.data(),8))return false;
                        ++stats.possible;checked=true;
                    }
                    test(A,B,C);
                }
            }
        }
        return true;
    }
    void search(int low,int depth,R a){
        ++stats.nodes;
        if(!Linear().reduce(g,n))return;
        ++stats.signed_pass;
        int used=0;
        if(iso)for(int u=0;u<3;u++)used+=bool(g[u]&~7u);
        if((!iso||used==3)&&!check(a))return;
        if(depth>=M[n]-3*k)return;
        Graph close{};
        for(int i=low;i<int(free_edges.size());i++){
            auto [x,y,hit]=free_edges[i];
            if(iso){
                if(y<3&&y>used)continue;
                if(cubic&&y>=3)continue;
            }else if(!(hit&a))continue;
            if(!close[x]){
                Mask z=bit(x);
                for(int d=0;d<3;d++)z|=neighbours(g,z);
                close[x]=z;
            }
            if(close[x]&bit(y))continue;
            g[x]^=bit(y);g[y]^=bit(x);
            search(i+1,depth+1,a&~hit);
            g[x]^=bit(y);g[y]^=bit(x);
        }
    }
    void run(const Graph& z,int h,int order){
        g=z;n=order;k=h;
        // An isolated basis is first in the component key.
        for(int i=0;i<n;++i)if(popcount(g[i])==2){
            int x=first(g[i]),y=first(g[i]&(g[i]-1));
            if(popcount(g[x])==2&&popcount(g[y])==2)iso=true;
        }
        if(iso){
            assert(n==21&&k==12&&g[0]==6&&g[1]==5&&g[2]==3);
            // 108b gives no further right angles among the old eighteen.
            Graph special{};
            special[0]=6;special[1]=5;special[2]=3;
            for(string w:{"afp","alo","beq","bjo","cdr","ckn","dim","ehn","fgm","gjk","hil"}){
                Mask a=0;
                for(char x:w)a|=bit(x-'a'+3);
                EACH(u,a)special[first(u)]|=a^mask(u);
            }
            cubic=key(g,n)==key(special,n);
            ++isolated;plastic+=cubic;
        }
        for(int i=0;i<n;i++)r[i]=popcount(g[i])/2;
        for(int i=0;i<n;i++){
            if(int(r[i])>k-8)return;
            EACH(u,g[i]&(bit(i)-1)){
                int j=first(u);
                Mask m=g[i]&g[j]&(bit(j)-1);
                if(!m)continue;
                bases.push_back(m|bit(i)|bit(j));
                if(int(r[i]+r[j]+r[first(m)])>k-4)return;
            }
        }
        assert(bases.size()==size_t(k));
        fill(0,0);stats.rows+=choices.size();
        assert(!choices.empty()&&choices.size()<=64);
        all=~R(0)>>(64-choices.size());
        for(int i=0;i<int(choices.size());i++)EACH(s,choices[i])where[first(s)]|=R(1)<<i;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            R pair=where[i]&where[j];
            if(!pair&&!iso)continue;
            if(int(r[i]+r[j])<=k-6)free_edges.push_back({i,j,pair});
            for(int l=0;l<j;l++){
                R tri=pair&where[l];
                if(!tri||!admissible(all&~tri))continue;
                EACH(a,tri){int w=countr_zero(a);at[w].push_back(groups.size());++count[w];}
                groups.push_back({tri,bit(i)|bit(j)|bit(l)});
            }
        }
        ++stats.graphs;
        search(0,0,all);
    }
};
void extend(const Graph& g){
    if(k>=15||!Linear().reduce(g,n))return;
    Graph far{};
    int m=min(21,n+3);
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


void four(){
    e=4;
    for(t=13;t<=15;t++){
        k=t-e;
        int lo=15;
        while(M[lo]<3*k)++lo;
        tested=possible=bare=sgn=rows=nodes=term=0;
        Dual().run(lo,18);
        for(const auto& g:stages[k]){
            n=0;
            while(g[n])++n;
            assert(n<=18&&3*k<=M[n]);
            Search().run(g);
        }
        cerr<<k<<" "<<bare<<" "<<sgn<<" "<<possible<<" "<<rows<<" "<<nodes<<" "<<tested<<" "<<term<<endl;
        assert(!term);
    }
}
void three(){
    k=12;t=18;e=3;
    Dual().run(18,21);
    for(k=12;k<=15;k++){
        stats={};
        t=k+3;
        int steps=0;
        for(const auto& g:stages[k]){
            n=0;
            while(g[n])++n;
            assert(n<=21&&3*k<=M[n]);
            if(!Linear().reduce(g,n))continue;
            extend(g);
            Fixed().run(g,k,n);
            if(++steps%1000==0)cerr<<"progress "<<k<<" "<<steps<<" "<<stats.nodes<<" "<<stats.terminal<<endl;
        }
        auto [a,b,c,d,p,f,h,i,j]=stats;
        cerr<<k<<" "<<stages[k].size()<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<p<<" "<<f<<" "<<h<<" "<<i<<" "<<j<<endl;
        assert(!j);
    }
    assert(isolated==3&&plastic==1);
}
int main(int argc,char** argv){
    assert(argc==2);
    int h=stoi(argv[1]);
    if(h==4)four();else{assert(h==3);three();}
}
