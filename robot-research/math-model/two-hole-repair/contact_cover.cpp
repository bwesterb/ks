// 107zzi. Remove all exceptional bases missable while selecting x.
// Generate the incidence structure on the other bases, then try
// to obstruct every repair by new pairs or triples of contacts.
#include "dense.hpp"
using namespace std;
#include "large-stars/real_path_signs.hpp"

constexpr Mask mask(Mask u){return u&-u;}
#define EACH(i,set) for(Mask i=(set);i;i&=i-1)
constexpr int M[]{0,0,1,3,4,6,7,9,11,13,16,18,21,24,26,28,31,33,36,39,42,45,48,51,55};

// n rays in the k remaining bases. t total bases, e removed, x occurs mu times.
int n,k,e,t,mu;
long long testedX,bare,sgn,nodes,rows;
Mask grouped[1<<24];
bool seen[1<<24];
vector<Mask> killed;

struct Search {
    Graph g{},r{};
    vector<Mask> bases,full,v[22];
    int cap;
    Mask tag,miss;

    // Hit every basis except miss. An omitted basis hit as a side
    // effect gives a full choice already counted.
    void fill(Mask choice,Mask banned){
        Mask opts=0;
        for(auto b:bases)if(b!=miss&&!(choice&b)){
            Mask m=b&~banned;
            if(!m)return;
            if(!opts||popcount(m)<popcount(opts))opts=m;
        }
        if(!opts){
            if(!miss || !(miss&choice))v[0].push_back(choice);
            return;
        }
        EACH(u,opts)fill(choice|mask(u),banned|g[first(u)]);
    }
    void descend(int h,Mask hit) {
        v[h+1].clear();
        for(Mask z:v[h])if((z&hit)!=hit)v[h+1].push_back(z);
    }

    // h choices made so far, p of them triples. Each edge in
    // allow is stored at its higher endpoint. Remove edges that
    // would create a triangle or four-cycle.
    void dfs(int h,int p,Mask labels,Graph allow){
        ++nodes;
        if(v[h].empty()){
            cerr<<"Unresolved "<<n<<" "<<h<<" "<<p<<endl;
            abort();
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
                Mask group=mask(a)|mask(b)|mask(c);
                if(!seen[group]&&grouped[group]==tag)++cnt;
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
        // Exclude earlier siblings. A chosen triple is independent
        // and no other chosen triple can intersect it.
        auto lev=killed.size();
        if(p<e)EACH(a,best&labels)EACH(b,a&(a-1))EACH(c,b&(b-1)){
            Mask group=mask(a)|mask(b)|mask(c);
            if(seen[group]||grouped[group]!=tag)continue;
            descend(h,group);
            Graph next=allow;
            EACH(x,group)next[first(x)]&=~group;
            dfs(h+1,p+1,labels^group,next);
            killed.push_back(group);seen[group]=true;
        }
        while(killed.size()>lev){seen[killed.back()]=false;killed.pop_back();}
    }

    void run(const Graph& z){
        g=z;++bare;
        if(!Linear().reduce(g,n))return;
        ++sgn;
        Mask labels=0;
        for(int i=0;i<n;++i)r[i]=popcount(g[i])/2;
        for(int i=0;i<n;++i){
            if(r[i]>=2)labels|=bit(i);
            assert(r[i]<=4);
            EACH(u,g[i]&(bit(i)-1)){
                int j=first(u);
                Mask m=g[i]&g[j]&(bit(j)-1);
                if(!m)continue;
                bases.push_back(m|bit(i)|bit(j));
                assert(int(r[i]+r[j]+r[first(m)])<=t-7);
            }
        }
        assert(bases.size()==size_t(k));
        if(popcount(labels)+(mu==1)<3*e)return;
        miss=0;
        fill(0,0);
        full=v[0];
        for(int fixed=0;fixed<n;++fixed)if(int(r[fixed])==mu){
            tag=++testedX;
            assert(tag==testedX);
            Mask available=0;
            // Each contact triple lies in a full choice through x.
            for(auto choice:full)if(choice&bit(fixed)){
                Mask pool=(labels|bit(fixed))&choice;
                EACH(a,pool)EACH(b,a&(a-1))EACH(c,b&(b-1)){
                    Mask group=mask(a)|mask(b)|mask(c);
                    grouped[group]=tag;available|=group;
                }
            }
            if(popcount(available)<3*e)continue;
            v[0]=full;
            for(Mask basis:bases)if(!(basis&bit(fixed))){
                miss=basis;
                fill(bit(fixed),g[fixed]);
            }
            rows+=v[0].size();
            sort(v[0].begin(),v[0].end(),[](Mask a,Mask b){return popcount(a)<popcount(b);});
            Graph allow{};
            for(int i=0;i<n;++i)for(int j=0;j<i;++j)
                if(int(r[i]+r[j])<=t-9)allow[i]|=bit(j);
            cap=M[n]-3*k;
            assert(0<=cap&&cap+e<22);
            dfs(0,0,available,allow);
        }
    }
};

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
        if(bare%5000==0)cerr<<"progress "<<k<<" "<<n<<" "<<bare<<" "<<nodes<<endl;
        Search().run(g);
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
        visit(0,t>=15?4:3);
        cout<<t<<" "<<e<<" "<<mu<<" "<<bare<<" "<<sgn<<" "<<testedX<<" "<<rows<<" "<<nodes<<endl;
        for(int s=lower;s<=upper;++s)cerr<<3*k-s<<" "<<part[s].size()<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    t=stoi(argv[1]);e=stoi(argv[2]);k=t-e;mu=stoi(argv[3]);
    assert(((e==3||e==4)&&((t==15&&(mu==1||mu==2))||(t==14&&mu==1)))
           ||(e==2&&t==15&&mu==1));
    int start=15;
    while(M[start]<3*k)++start;
    Dual().run(start,30-3*e);
}
