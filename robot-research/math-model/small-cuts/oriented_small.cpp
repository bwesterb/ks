// 057zzbo. The part B of size at most fifteen. Use the covered
// graph generator through 15 and the selection recursion of 057zzbj.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"

namespace {
template<int K> struct Side {
    // First K bits record centres. One bit per extra follows.
    static constexpr int extras=7-2*K,len=K+extras,words=1<<len;
    Mask safe[words]{},drop[3][words]{},ones[5]{};
    uint64_t counts[4][4]{};

    Side() {
        for (int i=0; i<words; ++i) {
            for (int j=0; j<len; ++j) if (i&bit(j)) ones[j]|=bit(i);
            for (int v=i&(bit(K)-1); v<words; v+=bit(K)) {
                Mask shared=(i&v)>>K;
                if (!shared) safe[i]|=bit(v);
                if (has_single_bit(shared)) drop[first(shared)][i]|=bit(v);
            }
        }
    }

    bool valid(Mask D) {
        for (int i=0; i<len; ++i) {
            if (!(D&ones[i])) return false;
            for (int j=0; j<i; ++j) if (!(D&~(ones[i]|ones[j]))) return false;
        }
        if (K==3) return true;
        // A with the two copies has size 18. An odd number of
        // its selections must have binary sum 11111.
        Mask even=1,odd=0;
        for (Mask p=D; p; p&=p-1) {
            int i=first(p);
            Mask a=0,b=0;
            for (Mask q=even; q; q&=q-1) a|=bit(first(q)^i);
            if (a&bit(31)) return true;
            for (Mask q=odd; q; q&=q-1) b|=bit(first(q)^i);
            even|=b;
            odd|=a;
        }
        return false;
    }

    vector<Mask> whole;
    void test(Mask C,Mask legal,int x,int y,int z,int u) {
        auto word=[&](Mask h) {
            Mask v=project(h,C)+((h&bit(x)) ? bit(K) : 0);
            if (K==2) v+=((h&bit(y)) ? 8 : 0)+((h&bit(z)) ? 16 : 0);
            return v;
        };
        Mask T=0;
        for (Mask h:whole) {
            Mask v=word(h);
            if (K==2 && !v) return;
            T|=bit(v);
        }
        Mask D=K==2 ? ~Mask(0) : 65535;
        for (Mask p=T; p; p&=p-1) D&=~safe[first(p)];
        if (K==3 && (C&bit(x))) legal&=~(ones[3]&ones[popcount(C&(bit(x)-1))]);

        // Use the full constraints on the copies only for the
        // necessary tests. D itself leaves illegal centre words in.
        if (!valid(D&legal)) return;
        if (K==2) for (int j=0; j<3; ++j) {
            bool ok=false;
            for (Mask p=T; p; p&=p-1) if (drop[j][first(p)]&D&legal) ok=true;
            if (!ok) return;
        }
        for (Mask q=all^C; q; q&=q-1) {
            int i=first(q);
            if (!(ready&bit(i))) deletions(i);
            bool ok=false;
            for (Mask h:gone[i]) if (D&legal&safe[word(h)]) { ok=true; break; }
            if (!ok) return;
        }
        if (!good_paths()) return;
        Mask X=bit(x);
        if (K==2) X|=bit(y)|bit(z);
        ++counts[u][popcount(X&~C)];
        cout<<K<<" "<<n<<" "<<u<<" "<<C<<" "<<x<<" "<<y<<" "<<z<<" "<<D;
        for (int i=0; i<n; ++i) cout<<" "<<g[i];
        cout<<"\n";
    }

    // Choose all remaining centres from the covered vertices.
    // The mask named must tracks old vertices still of degree two.
    void choose(Mask C,Mask left,int k,int u,Mask must) {
        if (k) {
            while (popcount(left)>=k && consistent>=0) {
                int i=first(left);
                left&=left-1;
                choose(C|bit(i),left,k-1,u,must);
            }
            return;
        }
        must&=~C;
        if (popcount(must)>extras) return;
        Mask legal=~Mask(0);
        int edges=0;
        for (Mask p=C; p; p&=p-1) {
            int i=first(p),a=popcount(C&(bit(i)-1));
            for (Mask q=g[i]&C&(bit(i)-1); q; q&=q-1) {
                int j=first(q),b=popcount(C&(bit(j)-1));
                ++edges;
                legal&=~(ones[a]&ones[b]);
            }
        }
        if (K==3 && edges==3) legal&=~(bit(0)|bit(8));

        if (K==3) {
            for (int x=0; x<n && consistent>=0; ++x)
                if (!(must&~bit(x))) test(C,legal,x,0,0,u);
        } else {
            // Nondecreasing order permits repeated extra endpoints.
            for (Mask a=all^C; a && consistent>=0; a&=a-1)
                for (Mask b=a; b; b&=b-1) for (Mask c=b; c; c&=c-1) {
                    int x=first(a),y=first(b),z=first(c);
                    if (!(must&~(bit(x)|bit(y)|bit(z)))) test(C,legal,x,y,z,u);
                }
        }
    }

    void marks(Mask fresh,int u,Mask need) {
        if (u<=K && popcount(need)<=len-u) choose(fresh,all^fresh,K-u,u,need);
    }

    void report() {
        for (int u=0; u<=K; ++u) for (int j=0; j<=extras; ++j)
            if (counts[u][j]) cerr<<K<<" "<<u<<" "<<j<<" "<<counts[u][j]<<"\n";
    }
};
Side<2> two;
Side<3> three;
array<Mask,3> near_sets;

void restore(int m,int u,Mask need) {
    Mask fresh=bit(m+u)-bit(m);
    all=bit(m+u)-1;
    n=m+u;
    for (int h=0; h<u; ++h) for (Mask q=near_sets[h]; q; q&=q-1)
        g[first(q)]|=bit(m+h);
    for (int e=0; e<(1<<(u*(u-1)/2)); ++e) {
        int j=0;
        for (int h=0; h<u; ++h) g[m+h]=near_sets[h];
        for (int h=1; h<u; ++h) for (int k=0; k<h; ++k) {
            if (e&bit(j)) {
                g[m+h]|=bit(m+k);
                g[m+k]|=bit(m+h);
            }
            ++j;
        }
        bool ok=true;
        for (int i=m; i<n && ok; ++i) {
            if (!g[i]) ok=false;
            for (int t=0; t<i; ++t) {
                Mask z=g[i]&g[t];
                if (popcount(z)>1 || (z && (g[i]&bit(t)))) { ok=false; break; }
            }
        }
        if (!ok) continue;

        ready=consistent=0;
        two.whole.clear();
        // All independent extensions to the uncovered centres.
        for (Mask z=fresh;; z=(z-1)&fresh) {
            Mask off=0;
            for (Mask p=z; p; p&=p-1) off|=g[first(p)];
            if (!(z&off)) for (Mask h:colourings) if (!(h&off)) two.whole.push_back(z|h);
            if (!z) break;
        }
        two.marks(fresh,u,need);
        if (consistent>=0) {
            three.whole=two.whole;
            three.marks(fresh,u,need);
        }
    }
    n=m;
    all=bit(m)-1;
    for (int i=0; i<n; ++i) g[i]&=all;
}

// Old neighbours of each uncovered centre have pairwise distance
// at least three. They can number at most floor(m/3).
void bundles(int m,int u,int j,Mask need,Mask prev) {
    assert(j<=u && u<=3);
    int unfilled=u==3 ? 1 : 5-u;
    if (popcount(need)>unfilled+(u-j)*(m/3)) return;
    if (j==u) { restore(m,u,need); return; }
    for (Mask p:sets) {
        if (p<prev) continue;
        bool ok=true;
        for (int k=0; k<j; ++k) if (popcount(near_sets[k]&p)>1) ok=false;
        if (!ok) continue;
        near_sets[j]=p;
        bundles(m,u,j+1,need&~p,p);
    }
}

void solve_oriented() {
    all=bit(n)-1;
    low=ready=0;
    consistent=0;
    for (int i=0; i<n; ++i) {
        if (popcount(g[i])<3) low|=bit(i);
        far[i]=all&~(g[i]|bit(i));
        for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
    }
    original.clear();
    for (int i=1; i<n; ++i) for (Mask v=g[i]&(bit(i)-1); v; v&=v-1) {
        int j=first(v);
        Mask z=g[i]&g[j]&(bit(j)-1);
        if (z) original.push_back(bit(i)|bit(j)|z);
    }
    bases=original;
    colourings.clear();
    visit(0,0);
    if (popcount(low)<=5) {
        two.whole=three.whole=colourings;
        two.marks(0,0,low);
        if (consistent>=0) three.marks(0,0,low);
    }
    if (n>=15 || !good_paths()) return;
    sets.clear();
    pack(0,all);
    for (int u=1; u<=3 && n+u<=15; ++u) {
        if (u==2) sets.push_back(0);
        bundles(n,u,0,low,0);
    }
}
} // namespace

int main() {
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* x=s; *x;) {
            if (*x<=32) { ++x; continue; }
            assert(n<15 && *x>='0' && *x<='9');
            g[n++]=strtoul(x,&x,10);
        }
        if (n) {
            ++seen[n];
            solve_oriented();
        }
    }
    assert(feof(stdin));
    uint64_t expected[16]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,7176,54227};
    for (int i=3; i<=15; ++i) assert(seen[i]==expected[i]);
    two.report();
    three.report();
}
