// Covered graphs of order eighteen with minimum degree at least
// three. Reuse 028b's canonical key and 051g's order of generation.
#define KS_ENUM18
#define main unused_covered_main
#include "../active-audit/classify.cpp"
#undef main

namespace {
struct Dense {
    std::set<Graph> bare,extra;
    uint64_t full=0,steps=0,out=0;
    static constexpr int n=18;

    static Mask far(const Graph& g,int i) {
        Mask z=g[i]|bit(i);
        for (int d=1; d<3; ++d) z|=neighbours(g,z);
        return (bit(n)-1)^z;
    }

    void add(const Graph& g) {
        // Choose a degree-two ray with the fewest possible
        // new neighbours. If none are available we are done.
        int need=-1;
        Mask options=bit(n)-1;
        for (int i=0; i<n; ++i) if (size_of(g[i])==2) {
            Mask q=far(g,i);
            if (!q) return;
            if (size_of(q)<size_of(options)) {
                need=i;
                options=q;
            }
        }
        if (!extra.insert(key(g,n)).second) return;
        ++steps;
        if (need<0) {
            ++out;
            for (Mask p:g) std::cout<<p<<" ";
            std::cout<<"\n";
        }
        for (int i=0; i<n; ++i) if (need<0 || need==i) {
            Mask eligible=need<0 ? far(g,i)&(bit(i)-1) : options;
            for (Mask q=eligible; q; q&=q-1) {
                int j=first(q);
                Graph h=g;
                h[i]|=bit(j);
                h[j]|=bit(i);
                add(h);
            }
        }
    }

    void visit(const Graph& g) {
        if (!bare.insert(key(g,n)).second) return;
        if (std::all_of(g.begin(),g.end(),[](Mask p){return p!=0;})) {
            ++full;
            extra.clear();
            add(g);
        }
        Mask possible[n];
        for (int i=0; i<n; ++i) possible[i]=far(g,i)&(bit(i)-1);
        for (int i=2; i<n; ++i) for (Mask u=possible[i]; u; u&=u-1) {
            int j=first(u);
            for (Mask v=possible[i]&possible[j]; v; v&=v-1) {
                int k=first(v);
                Graph q=g;
                q[i]|=bit(j)|bit(k);
                q[j]|=bit(i)|bit(k);
                q[k]|=bit(i)|bit(j);
                visit(q);
            }
        }
    }
};
}

int main() {
    Dense d;
    d.visit({});
    assert(d.full==650 && d.steps==6911775 && d.out==6050114);
    std::cerr<<"covered "<<d.full<<" "<<d.steps<<" "<<d.out<<"\n";
}
