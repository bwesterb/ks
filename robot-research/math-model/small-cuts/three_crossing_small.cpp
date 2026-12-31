// 057zzbt. Generate marked reduced graphs on B'.
// Arguments MODE MAX_SIZE U. Input from --list 17.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <map>
#include <array>
namespace {
using W=uint64_t;
struct Triple {
    // safe[w] contains words compatible with w. drop[k][w] allows
    // one collision, and requires it to occur at extra k.
    Mask safe[32]{}, drop[2][32]{}, ones[5]{}, oddtest[32]{};
    W counts[18][4][8]{}, flags[18][4][3]{};

    int mode, U;
    vector<Mask> whole;
    map<Mask, W> results;
    Triple() {
        for (int i=0; i<32; i++) {
            for (int j=0; j<5; j++) if (i&bit(j)) ones[j]|=bit(i);
            for (int v=i&7; v<32; v+=8) {
                Mask t=(i&v)>>3;
                if (!t) safe[i]|=bit(v);
                if (has_single_bit(t)) drop[first(t)][i]|=bit(v);
            }
            for (int j=1; j<32; j++) if (!(popcount(((~i)&31u)&j)&1)) oddtest[j]|=bit(i);
        }
    }
    bool feasible(Mask D, bool odd=true) {
        for (int i=0; i<5; i++) {
            if (!(D&ones[i])) return false;
            for (int j=0; j<i; j++) if (!(D&~(ones[i]|ones[j]))) return false;
        }
        if (odd) for (int j=1; j<32; j++) if (!(D&oddtest[j])) return false;
        return true;
    }
    bool ranks(Mask D) {
        for (int k=1; k<5; k++) for (int j=0; j<k; j++) {
            Mask q=(D&~ones[k])|((D&ones[k])>>bit(k));
            q=(q&~ones[j])|((q&ones[j])>>bit(j));
            if (popcount(q)<4) return false;
        }
        return true;
    }
    void test(Mask C, Mask legal, int x, int y, int u, Mask copies, int edges) {
        auto& stats=counts[n][u]; ++stats[0];
        auto word=[&](Mask h) {return project(h, C)+((h>>x&1)<<3)+((h>>y&1)<<4);};
        Mask T=0, D=~Mask(0);
        for (Mask h:whole) {int w=word(h); D&=~safe[w]; T|=bit(w);}
        if (!feasible(D)) return; stats[1]++;
        Mask legal2=legal;
        if (C&bit(x)) legal2&=~(ones[3]&ones[popcount(C&(bit(x)-1))]);
        if (C&bit(y)) legal2&=~(ones[4]&ones[popcount(C&(bit(y)-1))]);
        Mask v=D&legal2;
        if (!feasible(v, mode>0)) return;
        // Forget one extra bit, then one centre, to test each triple.
        Mask a=(D|D>>8)&0x00ff00ff, b=(D|D>>16)&65535;
        if (edges!=3&&popcount((b|b>>8)&255)<4) return;
        for (int j=0; j<3; j++) {
            if (popcount((a&~ones[j])|((a&ones[j])>>bit(j)))<4) return;
            if (popcount((b&~ones[j])|((b&ones[j])>>bit(j)))<4) return;
        }
        if (mode>0&&n<=16&&!ranks(D)) return;
        stats[2]++;
        for (int k=0; k<2; k++) {
            bool ok=false;
            for (Mask p=T; p; p&=p-1) if (D&legal&drop[k][first(p)]) ok=true;
            if (!ok) return;
        }
        stats[3]++;
        // Any deleted noncentre must make a compatible word possible.
        for (Mask q=all^C; q; q&=q-1) {
            int i=first(q);
            if (!(ready&bit(i))) deletions(i);
            bool hit=false;
            for (Mask h:gone[i]) if (v&safe[word(h)]) {hit=true; break;}
            if (!hit) return;
        }
        stats[4]++;
        if (!good_paths()) return;
        stats[5]++;
        flags[n][u][popcount((bit(x)|bit(y))&~C)]++;
        results[D]++;
        {
            cout<<n<<" "<<u<<" "<<C<<" "<<x<<" "<<y<<" "<<copies<<" "<<T<<" "<<D;
            for (int i=0;i<n;++i)cout<<" "<<g[i];
            cout<<"\n";
        }
    }
    void marks(Mask C, int u, Mask must) {
        must&=~C;
        if (popcount(must)>2) return;
        Mask legal=~Mask(0), copies=0;
        int edges=0;
        for (Mask p=C; p; p&=p-1) {
            int i=first(p), a=popcount(C&(bit(i)-1));
            if (popcount(g[i])==2&&(g[i]&g[first(g[i])])) copies|=bit(i);
            for (Mask d=g[i]&C&(bit(i)-1); d; d&=d-1) {
                int j=first(d), b=popcount(C&(bit(j)-1));
                edges++; legal&=~(ones[a]&ones[b]);
            }
        }
        if (edges==3) {
            if (mode>0) return;
            legal&=~(bit(0)|bit(8)|bit(16)|bit(24));
        }
        if (mode>=2&&popcount(copies)<mode-1) return;
        // Some legal centre word has to be absent on B', since
        // both A endpoints of the extras can be set to zero.
        Mask seen=0;
        for (Mask h:whole) seen|=bit(project(h, C));
        if (!(legal&255&~seen)) return;
        // Here x and y both belong to B. They are x_1 and x_2 in
        // the note. Only mode 0 permits an endpoint at a centre.
        Mask X=mode==0?all:all^C;
        bool reps=mode<3&&n<17;
        for (Mask a=X; a&&consistent>=0; a&=a-1)
        for (Mask b=reps?a:a&(a-1); b; b&=b-1) {
            int x=first(a), y=first(b);
            if (must&~(bit(x)|bit(y))) continue;
            bool ok=true;
            for (Mask q=C&~(bit(x)|bit(y)); q; q&=q-1) if (!g[first(q)]) ok=false;
            if (ok) test(C, legal, x, y, u, copies, edges);
        }
    }
    void choose(Mask C, Mask q, int k, int u, Mask must) {
        if (popcount(must&~C)>k+2) return;
        if (!k) {marks(C, u, must); return;}
        while (popcount(q)>=k&&consistent>=0) {
            int i=first(q); q&=q-1;
            choose(C|bit(i), q, k-1, u, must);
        }
    }
    array<Mask,3> near_sets;
    void restore(int m, int u, Mask need) {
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
                if (mode && !g[i]) ok=false;
                for (int t=0; t<i; ++t) {
                    Mask z=g[i]&g[t];
                    if (popcount(z)>1 || (z && (g[i]&bit(t)))) { ok=false; break; }
                }
            }
            if (!ok) continue;
            counts[n][u][6]++;
            ready=consistent=0;
            whole.clear();
            for (Mask z=fresh; ; z=(z-1)&fresh) {
                Mask off=0;
                for (Mask p=z; p; p&=p-1) off|=g[first(p)];
                if (!(z&off)) for (Mask h:colourings) if (!(h&off)) whole.push_back(z|h);
                if (!z) break;
            }
            choose(fresh, bit(m)-1,3-u, u, need);
        }
        n=m;
        all=bit(m)-1;
        for (int i=0; i<n; ++i) g[i]&=all;
    }
    // need tracks the remaining old degree-two rays.
    void bundles(int m, int u, int j, Mask need, Mask prev) {
        if (popcount(need)>5-u+(u-j)*(m/3)) return;
        if (mode>=2&&popcount(need)<mode-1) return;
        if (j==u) { restore(m, u, need); return; }
        for (Mask p:sets) {
            if (p<prev) continue;
            bool ok=true;
            for (int k=0; k<j; ++k) if (popcount(near_sets[k]&p)>1) ok=false;
            if (!ok) continue;
            near_sets[j]=p;
            bundles(m, u, j+1, need&~p, p);
        }
    }
    void solve() {
        all=bit(n)-1; low=ready=consistent=0;
        for (int i=0; i<n; ++i) if (popcount(g[i])<3) low|=bit(i);
        if (popcount(low)>5-U+U*(n/3)) return;
        for (int i=0; i<n; ++i) {
            far[i]=all&~(g[i]|bit(i));
            for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
        }
        if (mode>=2&&popcount(low)<mode-1) return;
        original.clear();
        for (int i=1; i<n; i++) for (Mask v=g[i]&(bit(i)-1); v; v&=v-1) {
            int j=first(v);
            Mask z=g[i]&g[j]&(bit(j)-1);
            if (z) original.push_back(bit(i)|bit(j)|z);
        }
        bases=original;
        colourings.clear(); visit(0,0);
        if (U==0) {
            whole=colourings;
            choose(0, all,3,0, low);
        }else {
            if (!good_paths()) return;
            sets.clear(); pack(0, all); if (U>=2||!mode) sets.push_back(0);
            bundles(n, U,0, low,0);
        }
    }
    void show() {
        for (int i=3; i<18; i++) for (int u=0; u<=3; u++) if (counts[i][u][0]) {
            cerr<<i<<" "<<u;
            for (auto v:counts[i][u])cerr<<" "<<v;
            cerr<<" +";
            for (auto v:flags[i][u])cerr<<" "<<v;
            cerr<<" t="<<double(clock())/CLOCKS_PER_SEC<<"\n";
        }
        cerr<<"types "<<results.size()<<"\n";
    }
};
}
int main(int argc, char**argv) {
    assert(argc==4);
    ios::sync_with_stdio(false);
    Triple t;
    t.mode=atoi(argv[1]);
    int M=atoi(argv[2]);
    t.U=atoi(argv[3]);
    assert(t.mode>=0 && t.mode<=3 && M>=3 && M<=17 && t.U>=0 && t.U<=3);
    char s[4096];
    int taken[18]{};
    while (fgets(s, sizeof s, stdin)) {
        n=0;
        for (char*x=s; *x; ) {if (*x<=32) {++x; continue;}g[n++]=strtoul(x,&x,10);}
        if (n+t.U>M) break;
        taken[n]++;
        t.solve();
    }
    int expected[]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,7176,54227,488458,5231704};
    for (int i=3; i+t.U<=M; i++) assert(taken[i]==expected[i]);
    t.show();
}
