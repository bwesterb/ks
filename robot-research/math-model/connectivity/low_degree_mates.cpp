// Forced-one check when every mate of the designated ray has degree at most 3.
// Reuse the exact graph keys, mask arithmetic and adjacency unions of 028b.
// Its unused renamed entry point can trigger an implicit-return warning.
#define main unused_context_main
#include "../active-audit/classify.cpp"
#undef main
#include "../squared_intervals.hpp"

struct Counts {
    uint64_t bare=0, covered=0, nodes=0, failures=0, unresolved=0;
};

// Search matchings hitting all independent transversals, as in 037b.
struct Matching {
    int m;
    const Graph& g;
    Counts& counts;
    vector<Mask> bases;
    Graph match{};

    Matching(int m, const Graph& g, Counts& counts, int order)
      : m(m), g(g), counts(counts) {
        for (int i=0; i<m; ++i) for (int j=0; j<i; ++j) if (g[i]&bit(j)) {
            Mask z=g[i]&g[j]&(bit(j)-1);
            if (z) bases.push_back(bit(i)|bit(j)|z);
        }
        search(0,(order-1-m)/2);
    }

    Mask colour(Mask selected, Mask excluded) {
        Mask options=0;
        for (Mask t : bases) if (!(selected&t)) {
            Mask q=t&~excluded;
            if (!q) return 0;
            if (!options || size_of(q)<size_of(options)) options=q;
        }
        if (!options) return selected;
        for (Mask r=options; r; r&=r-1) {
            int i=first(r);
            Mask s=colour(selected|bit(i),excluded|g[i]|match[i]);
            if (s) return s;
            excluded|=bit(i);
        }
        return 0;
    }

    void test() {
        ++counts.failures;
        Mask q[cosine::Max]={};
        std::copy_n(g.begin(),m,q);
        int n=m+1;
        auto edge=[&](int i,int j) {q[i]|=bit(j); q[j]|=bit(i);};
        for (int i=0; i<m; ++i) if (match[i] && first(match[i])>i) {
            assert(n+2<=cosine::Max);
            edge(m,n); edge(m,n+1); edge(n,n+1);
            edge(i,n); edge(first(match[i]),n+1);
            n+=2;
        }
        cosine::Test filter;
        if (filter.refuted(n,q,8)) return;
        ++counts.unresolved;
        std::cout << "open " << m << " " << n;
        for (int i=0; i<n; ++i) std::cout << " " << q[i];
        std::cout << std::endl;
    }

    void search(Mask used,int budget) {
        ++counts.nodes;
        Mask s=colour(0,0);
        if (!s) {test(); return;}
        if (!budget) return;
        for (Mask p=s&~used; p; p&=p-1)
            for (Mask r=p&(p-1); r; r&=r-1) {
                int i=first(p), j=first(r);
                match[i]=bit(j);
                match[j]=bit(i);
                search(used|bit(i)|bit(j),budget-1);
                match[i]=match[j]=0;
            }
    }
};

// Add triangles first, then edges outside triangles. The union of the
// triangles is recoverable from every graph in the second phase.
struct Covered {
    int m, order;
    Counts counts{};
    std::set<Graph> bare, extras;

    void visit(const Graph& g,bool extra=false) {
        if (!(extra ? extras : bare).insert(key(g,m)).second) return;
        bool full=std::all_of(g.begin(),g.begin()+m,[](Mask x){return x!=0;});
        if (full) {
            if (!extra) ++counts.bare;
            ++counts.covered;
            if (order) {
                Matching(m,g,counts,order);
            } else {
                for (int i=0; i<m; ++i) std::cout << g[i] << ' ';
                std::cout << '\n';
            }
        }
        Mask far[active_limit];
        for (int i=0; i<m; ++i) {
            Mask z=bit(i);
            for (int d=0; d<3; ++d) z|=neighbours(g,z);
            far[i]=(bit(i)-1)&~z;
        }
        if (full) {
            if (!extra) extras.clear();
            for (int i=1; i<m; ++i) for (Mask y=far[i]; y; y&=y-1) {
                int j=first(y);
                Graph h=g;
                h[i]|=bit(j); h[j]|=bit(i);
                visit(h,true);
            }
        }
        if (extra) return;
        for (int i=2; i<m; ++i) for (Mask y=far[i]; y; y&=y-1) {
            int j=first(y);
            for (Mask z=far[i]&far[j]; z; z&=z-1) {
                int k=first(z);
                Graph q=g;
                q[i]|=bit(j)|bit(k);
                q[j]|=bit(i)|bit(k);
                q[k]|=bit(i)|bit(j);
                visit(q);
            }
        }
    }
};

int main(int argc, char** argv) {
    // The small type checks can use the same generator without the matching search.
    if (argc==3 && std::string(argv[1])=="--list") {
        int limit=std::stoi(argv[2]);
        assert(3<=limit && limit<=active_limit);
        for (int m=3; m<=limit; ++m) Covered{m,0}.visit({});
        return 0;
    }
    int order=argc>1 ? std::stoi(argv[1]) : 23;
    assert(order==23 || order==24);
    std::cout << "m bare covered nodes failures open\n";
    for (int m=3; m<=order-7; ++m) {
        Covered C{m,order};
        C.visit({});
        auto [b,c,n,f,r]=C.counts;
        std::cout << m << " " << b << " " << c << " " << n << " " << f << " " << r << std::endl;
        assert(!r);
    }
}
