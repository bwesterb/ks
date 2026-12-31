// 057zzax. Generate basis lists that could lose incidence rank modulo
// a prime at least five. Emit graph6 to the 057zzaj path checker.
// C++20 with 128-bit intermediate integers. Keep assertions enabled.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include "frame_profile.hpp"
#include <cstdlib>

constexpr int MAXH=16;
int n, T, m, h, k, l, H, cap, target;
uint64_t starts, nodes, leaves, trials, total;

// One sign class per side of each bipartite component on ordinary edges.
struct Colors {
    U same[MAXT]{}, opposite[MAXT]{};

    Colors() {
        for (int i=0; i<T; i++) same[i]=bit(i);
    }

    bool join(int i, int j, const Node& z) {
        if (same[i]&bit(j)) return false;
        if (opposite[i]&bit(j)) return true;
        U a=same[i]|opposite[j], b=same[j]|opposite[i];
        // Three nonzero terms summing to zero cannot include an opposite
        // pair. Nor can all three equal each other in characteristic >= 5.
        for (int x=k+l; x<H; x++) {
            U t=z.rays[x]&(a|b);
            if (((t&a) && (t&b)) || t==z.rays[x]) return false;
        }
        for (U t=a; t; t&=t-1) {
            same[fst(t)]=a;
            opposite[fst(t)]=b;
        }
        for (U t=b; t; t&=t-1) {
            same[fst(t)]=b;
            opposite[fst(t)]=a;
        }
        return true;
    }
};

// Compress the incidence equations to one variable per component.
// For a real-independent candidate find one nonzero maximal minor.
// Only primes dividing it can lower the rank.
bool exceptional(const Node& z, const Colors& c) {
    U left=bit(T)-1;
    int a[MAXH][MAXH], cols=0;
    while (left) {
        if (cols==H-3) return false;
        int u=fst(left);
        U p=c.same[u], q=c.opposite[u];
        left &= ~(p|q);
        for (int i=0; i<H; i++)
            a[i][cols]=cnt(z.rays[i]&p)-cnt(z.rays[i]&q);
        cols++;
    }
    for (int i=0; i<H; i++) {
        int w=0;
        for (int j=0; j<cols; j++) if (a[i][j])
            w=w ? 6 : abs(a[i][j]);
        // A single term of absolute value 1 through 4 cannot cancel.
        if (w>=1 && w<=4) return false;
    }
    trials++;
    int64_t b[MAXH][MAXH];
    auto copy_matrix=[&] {
        for (int i=0; i<H; i++) for (int j=0; j<cols; j++)
            b[i][j]=a[i][j];
    };
    copy_matrix();
    int64_t d=1;
    for (int j=0; j<cols; j++) {
        int t=j;
        while (t<H && !b[t][j]) t++;
        if (t==H) return false;
        if (t!=j) for (int u=j; u<cols; u++) swap(b[t][u],b[j][u]);
        // Fraction-free elimination. All b entries are signed minors.
        for (int i=j+1; i<H; i++) for (int u=j+1; u<cols; u++)
            b[i][u]=((__int128)b[i][u]*b[j][j]-(__int128)b[i][j]*b[j][u])/d;
        d=b[j][j];
    }
    d=abs(d);
    assert(d>0);
    while (d%2==0) d/=2;
    while (d%3==0) d/=3;
    auto drops=[&](int64_t p) {
        copy_matrix();
        for (int j=0; j<cols; j++) {
            int t=j;
            while (t<H && b[t][j]%p==0) t++;
            if (t==H) return true;
            if (t!=j) for (int u=j; u<cols; u++) swap(b[t][u],b[j][u]);
            for (int i=j+1; i<H; i++) for (int u=j+1; u<cols; u++)
                b[i][u]=((__int128)b[i][u]*b[j][j]-(__int128)b[i][j]*b[j][u])%p;
        }
        return false;
    };
    for (int64_t p=5; p*p<=d; p+=2) if (d%p==0) {
        if (drops(p)) return true;
        while (d%p==0) d/=p;
    }
    return d>1 && drops(d);
}

// Insert ordinary edges by filling one deficient basis at a time.
Set edges;
void finish(const Node& z, const Colors& c) {
    nodes++;
    if (nodes%100000000==0 && getenv("TRACE"))
        cerr<<"progress "<<n<<' '<<h<<' '<<starts<<' '<<nodes<<' '<<leaves<<' '<<total<<'\n';
    U avail=z.available(T);
    if (!avail) {
        leaves++;
        if (exceptional(z,c)) {
            z.emit(n);
            total++;
        }
        return;
    }
    int best=-1, score=100000;
    U candidates=0;
    for (U t=avail; t; t&=t-1) {
        int i=fst(t);
        U p=z.far(i)&avail&~c.same[i];
        if (cnt(p)<z.room[i]) return;
        int cost=100*(cnt(p)-z.room[i])-10*(z.g[i]!=0)-z.room[i];
        if (cost<score) {
            score=cost;
            best=i;
            candidates=p;
        }
    }
    if (z.used>H && z.used<n-10 && !edges.insert(key(z.g,T)).second) return;
    auto complete=[&](auto&& self, const Node& r, const Colors& d, U p)->void {
        if (!r.room[best]) {
            finish(r,d);
            return;
        }
        bool isolated=false;
        while (cnt(p)>=r.room[best]) {
            int j=fst(p);
            p^=bit(j);
            if (!r.g[j] && exchange(isolated,true)) continue;
            Colors e=d;
            if (!e.join(best,j,r)) continue;
            Node o=r;
            o.add(bit(best)|bit(j));
            self(self,o,e,p&o.far(best));
        }
    };
    complete(complete,z,c,candidates);
}

// While only high rays have been installed, the graph on the rays
// with loops marking the fourfold ones suffices. Fivefold rays are
// isolated and identical. Their count at each depth is fixed.
using Small=array<uint16_t,MAXH>;
struct SmallHash {
    size_t operator()(const Small& a) const {
        uint64_t r=0;
        for (auto x : a) r=(r+x)*0xc6a4a7935bd1e995ULL;
        return r;
    }
};
unordered_set<Small,SmallHash> shapes[MAXH+1];

bool fresh(const Node& z) {
    if (z.used<=l) return true;
    G g{};
    for (int i=l; i<z.used; i++) for (int j=l; j<i; j++)
        if (z.rays[i]&z.rays[j]) {
            g[i-l] |= bit(j-l);
            g[j-l] |= bit(i-l);
        }
    G rows=key(g,z.used-l,bit(min(k,z.used-l))-1);
    Small code{};
    for (int i=0; i<z.used-l; i++) code[i]=rows[i];
    auto& seen=shapes[z.used];
    if (seen.size()>=1000000) seen.clear();
    return seen.insert(code).second;
}

// Test the last inserted clique. Its allowed order is defined by
// repeatedly deleting a minimum-score clique of smallest multiplicity.
bool valid(const Node& z) {
    if (z.cost>cap) return false;
    int d[MAXH]{}, sum[MAXT]{};
    for (int j=0; j<z.used; j++) {
        int r=cnt(z.rays[j]);
        for (U t=z.rays[j]; t; t&=t-1) d[j]+=z.weight(fst(t))-(r-2);
        if (5*r+2*d[j]>=T || 1+6*r+2*d[j]>n) return false;
        for (U t=z.rays[j]; t; t&=t-1) sum[fst(t)]+=d[j];
    }
    auto score=[&](int j) {
        int w=0;
        for (U t=z.rays[j]; t; t&=t-1) w+=sum[fst(t)]-d[j];
        return pair(d[j],w);
    };
    int last=z.used-1;
    auto low=score(last);
    for (int j=last-1; j>=0 && cnt(z.rays[j])==cnt(z.rays[last]); j--)
        if (score(j)<low) return false;

    // Cheapest possible additional pairs of high rays.
    int first=0, second=0;
    for (int i=0; i<T; i++) {
        first+=z.room[i]==3;
        second+=z.room[i]>=2;
    }
    int slots=5*max(0,l-z.used)+4*min(k,max(0,k+l-z.used))
             +3*min(h,H-z.used);
    if (z.cost+max(0,slots-first)+max(0,slots-first-second)>cap)
        return false;

    // Upper-bound the final cost when only threefold rays remain.
    if (z.used>=k+l+2) {
        int V=0, C=z.cost;
        for (int j=k+l; j<z.used; j++) V+=d[j];
        for (int a=z.used-k-l; a<h; a++) {
            int y=V/(a-1);
            C+=y;
            V+=2*y;
        }
        if (C<target) return false;
    }
    if (slots<9) {
        U avail=z.available(T);
        for (U t=avail; t; t&=t-1) {
            int i=fst(t);
            if (cnt(z.far(i)&avail)<z.room[i]) return false;
        }
    }
    return true;
}

void generate(const Node& z) {
    if (!fresh(z)) return;
    if (z.used==H) {
        starts++;
        edges.clear();
        finish(z,Colors());
        return;
    }
    auto clique=[&](auto&& self, U t, U c, int p)->void {
        if (cnt(c)<p) return;
        if (!p) {
            Node r=z;
            r.add(t);
            if (valid(r)) generate(r);
            return;
        }
        bool isolated=false;
        for (U a=c; a; a&=a-1) {
            int i=fst(a);
            if (!z.g[i] && exchange(isolated,true)) continue;
            self(self,t|bit(i),z.far(i)&(a&(a-1)),p-1);
        }
    };
    clique(clique,0,z.available(T),z.used<l ? 5 : z.used<l+k ? 4 : 3);
}

int main(int argc, char** argv) {
    // Optional inclusive range on 100*n+h, useful for splitting a run.
    assert(argc==1 || argc==3);
    int lo=argc==3 ? atoi(argv[1]) : 0;
    int hi=argc==3 ? atoi(argv[2]) : 3199;
    for (n=1; n<=31; n++)
    for (h=0; h<=n; h++)
    for (k=0; k<=n-h; k++)
    for (l=0; l<=n-h-k; l++) {
        if (100*n+h<lo || 100*n+h>hi) continue;
        int mass=4*h+6*k+9*l;
        if (mass<36 || (mass==36 && h && k)) continue;
        H=h+k+l;
        m=n-H;
        int W=3*h+4*k+5*l;
        if ((2*m+W)%3) continue;
        T=(2*m+W)/3;
        if (T>n-5) continue;
        int r=l ? 5 : k ? 4 : 3;
        if (T<=5*r || n<1+6*r) continue;
        cap=((n-15)*(h+2*k+3*l))/6-(h+4*k+9*l);
        target=max({0,W-T,2*W-3*T});
        if (target>cap) continue;
        assert(H>=4 && H<=MAXH && T<=MAXT);
        for (auto& s : shapes) s.clear();
        starts=nodes=leaves=trials=total=0;
        generate(Node());
        cerr<<n<<' '<<T<<' '<<h<<' '<<k<<' '<<l<<' '<<starts<<' '<<nodes
            <<' '<<leaves<<' '<<trials<<' '<<total<<'\n';
    }
}
