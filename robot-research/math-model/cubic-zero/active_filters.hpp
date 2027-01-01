// 091g. Inserted after the bare graph and path-sign definitions of 028b and pole_signs.py.
// T is the total number of retained contexts, including k pairs.
#include "domains.hpp"

struct Filter {
    Mask must = 0;
    int r[18]{}, K[18]{}, pairD[18]{}, T, k;
    Graph bare;
    Set incident[18];
    vector<Mask> full,paired_full;

    bool init(const Graph& g, int pairs, const vector<Mask>& contexts,
              const vector<pair<int,int>>&edge) {
        T=contexts.size();
        k=pairs;
        bare=g;
        for (Mask t:contexts) {
            for (Mask m=t;m;m&=m-1) ++r[first(m)];
            if(size_of(t)==3) {
                full.push_back(t);
                if(t<bit(2*k)) paired_full.push_back(t);
            }
        }
        assert(T==TOTAL && k>=5 && k<=8);
        Mask repeated=0;
        for (int i=0;i<18;i++) {
            if(r[i]>=2)repeated|=bit(i);
            for(Mask p=g[i];p;p&=p-1)K[i]+=r[first(p)]-1;
        }
        // Every pair is needed. A triple with a private occurrence is needed,
        // as is every context when T=9.
        for(Mask t:contexts)if(T==9||size_of(t)==2||(t&~repeated)) {
            for(Mask m=t;m;m&=m-1) {
                int i=first(m);
                int d=size_of(g[i]&~t&repeated);
                if(!d)must|=bit(i);
                if(size_of(t)==2)pairD[i]=d;
            }
        }
        for (size_t e=0;e<edge.size();e++){
            auto [i,j]=edge[e];
            incident[i].set(e);incident[j].set(e);
        }
        for (int i=0;i<18;i++) if(r[i]+K[i]+bool(must&bit(i))>T-2)return false;
        return true;
    }

    // For nine contexts, at most two pairs can have an endpoint with
    // fewer than two blockers. Add forced incidences to the branching
    // rows. The minimality test uses only true transversal rows.
    bool needs(const Set& free,Set& options,size_t&least,const Graph& g)const{
        Mask need=0;
        for(Mask m=must;m;m&=m-1){
            int i=first(m);
            if(g[i]==bare[i])need|=bit(i);
        }
        if(T==9) {
            Mask low=0;
            int d[18];
            for(int i=0;i<2*k;i++) {
                d[i]=pairD[i]+size_of(g[i]&~bare[i]);
                if(d[i]<2 && d[i]+int((free&incident[i]).count())<2)low|=bit(i/2);
            }
            if(size_of(low)>2)return false;
            if(size_of(low)==2)for(int i=0;i<2*k;i++)
                if(!(low&bit(i/2))&&d[i]<2)need|=bit(i);
        }
        for(Mask m=need;m;m&=m-1){
            Set a=incident[first(m)]&free;
            if(!a.any())return false;
            if(a.count()<least){least=a.count();options=a;}
        }
        return true;
    }

    // The prospective edge raises K[i] by r[j] and K[j] by r[i].
    // Recheck the two vertex bounds and all affected edge bounds.
    bool fits(const Graph& g,int i,int j)const{
        int u=K[i]+r[j],v=K[j]+r[i];
        if(u+r[i]>T-2||v+r[j]>T-2||u+v>T-1)return false;
        for(Mask m=g[i]&~bare[i];m;m&=m-1)if(u+K[first(m)]>T-1)return false;
        for(Mask m=g[j]&~bare[j];m;m&=m-1)if(v+K[first(m)]>T-1)return false;
        return true;
    }

    // For a full context of three paired vertices, the partners cannot
    // have a perfect matching of contacts to any other full context.
    bool good_triples(const Graph& g)const {
        for(Mask w:paired_full){
            int a=first(w)^1;
            Mask v=w&(w-1);
            int b=first(v)^1,c=first(v&(v-1))^1;
            for(Mask t:full)if(t!=w) {
                for(Mask u=t&g[a];u;u&=u-1){
                    Mask x=t^bit(first(u));
                    for(Mask s=x&g[b];s;s&=s-1)
                        if((x^bit(first(s)))&g[c])return false;
                }
            }
        }
        return true;
    }
};

// Group by a full adjacency matrix after sorting pairs and unpaired
// vertices separately. A hit includes every edge. Evictions, ties
// and collisions in refinement can only cause extra tests.
struct Cache {
    using Row=array<uint64_t,3>;
    static constexpr int count=1<<20;
    Row table[count]{};

    bool fresh(const Graph& g,int k){
        uint64_t c[18],d[18];
        for(int i=0;i<18;i++)c[i]=size_of(g[i])+32*(i<2*k);
        for(int step=0;step<4;step++) {
            for(int i=0;i<18;i++){
                uint64_t v=c[i]*997;
                for(Mask a=g[i];a;a&=a-1) {
                    uint64_t u=c[first(a)];
                    v+=(u+13)*(u+53);
                }
                d[i]=v;
            }
            std::copy_n(d,18,c);
        }
        int p[18], pairs[18];
        assert(5<=k && k<=8);
        for(int i=0;i<k;i++)pairs[i]=2*i+(c[2*i+1]<c[2*i]);
        std::sort(pairs,pairs+k,[&](int i,int j){
            return std::tuple(c[i],c[i^1],i)<std::tuple(c[j],c[j^1],j);
        });
        for(int i=0;i<k;i++){p[2*i]=pairs[i];p[2*i+1]=pairs[i]^1;}
        std::iota(p+2*k,p+18,2*k);
        std::sort(p+2*k,p+18,[&](int i,int j){return std::pair(c[i],i)<std::pair(c[j],j);});
        Row code{};
        int r=0;
        for(int i=1;i<18;i++)for(int j=0;j<i;j++,r++)
            if(g[p[i]]&bit(p[j]))code[r/64]|=uint64_t(1)<<(r%64);
        uint64_t h=code[0]*137+code[1]*31+code[2];
        h=(h^(h>>27))*0x9E3779B97F4A7C15ULL;
        Row& old=table[h>>44];
        if(old==code)return false;
        old=code;
        return true;
    }
};
uint64_t triad=0, signs=0, unique_trials=0, shallow=0;

bool passes(const Graph& g,int k) {
    ++triad;
    Mask h[27]{};
    int pole=18+k;
    std::copy_n(g.begin(),18,h);
    for(int i=0;i<k;i++){
        h[2*i]|=bit(18+i);
        h[2*i+1]|=bit(18+i);
        h[18+i]=bit(pole)|bit(2*i)|bit(2*i+1);
        h[pole]|=bit(18+i);
    }
    if(!paths<27>(h,pole+1,18))return false;
    ++signs;
    static Cache cache;
    if(!cache.fresh(g,k))return false;
    ++unique_trials;
    static support::Test test;
    if(test.refuted(pole+1,h,8))return false;
    ++shallow;
    return !cosine::Test().refuted(pole+1,h,34);
}
