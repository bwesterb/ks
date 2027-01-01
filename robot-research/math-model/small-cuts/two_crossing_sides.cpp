// 057zzbu. Generate a reduced side through seventeen.
// Arguments U MIN_SIZE MAX_SIZE. Read covered cores from --list 17.
#include "two_crossing.hpp"

namespace {
struct Pair {
    int c, d, mask;
    W p2[2][4], dubs[6];
    int extras[4];
};
struct Gen {
    int U;
    vector<Raw> raw;
    W kept[19][4]{};
    Mask fresh;
    Mask allowed;
    void print() {
        output_raw(raw);
        raw.clear();
    }
    void record(int c, int d, const Block& blk, const int* L, const Pair&z, int r) {
        Mask xy=0;
        Slots pos{};
        pos[0]=c; pos[1]=d;
        for (int j=0; j<4; j++) {
            int a=blk.v[j];
            int v=a<r-2?L[z.extras[a]]:a==r-2?c:d;
            pos[j+2]=v;
            xy|=bit(v);
        }
        if ((!g[c]&&!(xy&bit(c)))||(!g[d]&&!(xy&bit(d)))) return;
        int flags=n<=16;
        bool co=(allowed&bit(c))&&!(xy&bit(c));
        bool doo=(allowed&bit(d))&&!(xy&bit(d));
        if (n<=17) {
            if (co) flags|=2;
            if (doo) flags|=4;
        }
        if (co&&doo&&!(g[c]&bit(d))) flags|=8;
        if (!flags) return;
        for (int i=0; i<4; i++) if (flags&bit(i)) kept[n][i]++;
        raw.push_back({blk.t, pos,(unsigned char) flags,0});
    }

    W stats[19][7][8]{};
    W counts[19][3]{};
    W on[6]{};
    vector<Pair>ps[7];
    vector<Mask>whole;

    Gen() {
        start_expansion();
        for (int j=0; j<6; j++) for (int i=0; i<64; i++) if (i&bit(j)) on[j]|=flag(i);
        for (int r=2; r<=6; r++) for (int d=1; d<r; d++) for (int c=0; c<d; c++) {
            int m=bit(c)|bit(d);
            Pair z{c, d, m,{},{},{}}; int h=0;
            for (int i=0; i<r; i++) if (!(m&bit(i))) z.extras[h++]=i;
            int t=0;
            for (int i=0; i<r; i++) if (!(m&bit(i))) for (int j=0; j<i; j++) if (!(m&bit(j))) {
                for (int k:{0, int(bit(c)), int(bit(d)), m}) z.dubs[t]|=flag(k|bit(i)|bit(j));
                t++;
            }
            for (int i=0; i<r-2; i++) {
                int p=bit(z.extras[i]);
                z.p2[0][i]=flag(p)|flag(bit(d)|p);
                z.p2[1][i]=flag(p)|flag(bit(c)|p);
            }
            ps[r].push_back(z);
        }
    }
    void test(Mask R, Mask centres=~Mask(0)) {
        int r=popcount(R);
        auto &s=stats[n][r]; s[0]++;
        W actual=0;
        for (Mask h:whole) {
            int v=project(h, R);
            if (!v) return;
            actual|=flag(v);
        }
        s[1]++;
        int L[6], i=0;
        for (Mask q=R; q; q&=q-1) L[i++]=first(q);
        W deleted[18]{};
        // Select the two centre positions. Close all other coordinates
        // upward before assigning multiplicities to the physical marks.
        for (auto&z:ps[r]) {
            int c=L[z.c], d=L[z.d];
            int m=bit(c)|bit(d);
            if (fresh&~m) continue;
            if (n==17&&!(m&allowed&centres)) continue;

            ++s[2];
            W t=actual;
            for (int i=0; i<r-2; i++) {
                int j=z.extras[i];
                t|=(t&~on[j])<<bit(j);
            }
            bool ok=true;
            for (int i=0; i<r-2; i++) {
                int j=z.extras[i];
                if (!((t>>bit(j))&~(t|on[j]))) ok=false;
            }
            if (!ok) continue;
            ++s[3];
            // Six distinct marks allow the opposite-side prescriptions
            // to be tested before expanding. Here t uses vertex order.
            if (r==6) {
                for (int j=0; j<2; j++) for (int i=0; i<4; i++) if (!(z.p2[j][i]&~t)) ok=false;
                for (W v:z.dubs) if (!(v&~t)) ok=false;
                if (popcount((flag(0)|flag(bit(z.c))|flag(bit(z.d))|flag(z.mask))&~t)<3) ok=false;
                if (!ok) continue;
            }
            ++s[4];
            // Each deletion outside the centres must add a word outside t.
            for (Mask q=all^m; q; q&=q-1) {
                int i=first(q);
                if (!(ready&bit(i))) deletions(i);
                if (!deleted[i]) {
                    W a=0;
                    for (Mask h:gone[i]) a|=flag(project(h, R));
                    deleted[i]=a;
                }
                if (!(deleted[i]&~t)) {ok=false; break;}
            }
            if (!ok) continue;
            ++s[5];
            W canon=0;
            for (W h=t; h; h&=h-1) {
                int j=countr_zero(h);
                int p=project(j, z.mask)*16+project(j,63^z.mask);
                canon|=flag(p);
            }
            auto&exp=extend_type(r, canon);
            if (exp.empty()) continue;
            ++s[6];
            for (auto&blk:exp) {
                ++s[7];
                record(c, d, blk, L, z, r);
            }
        }
    }
    void choose(Mask a, Mask q) {
        if (popcount(a)>=3) test(a);
        if (popcount(a)<6) for (; q; q&=q-1) choose(a|bit(first(q)), q&(q-1));
    }
    struct Template{Mask marks, centres;};
    vector<Template> templates;
    // At order seventeen with a restored centre, test the two
    // colour classes on the opposite side omitting that centre.
    Mask approve(Mask a) {
        Mask ok=0;
        for (Mask q=a&low; q; q&=q-1) {
            Mask c=q&-q;
            Mask occ[2]{}, b=a^c;
            int r=popcount(b);
            for (Mask h:colourings) occ[bool(h&c)]|=bit(project(h, b));
            int m=bit(r)-1;
            auto hits=[](int u, int v) {
                for (int s=v; ; s=(s-1)&v) {if (u&bit(s)) return false; if (!s) return true;}
            };
            for (int u=0; u<=m; u++) {
                if (!hits(occ[0], m^u)) continue;
                if (hits(occ[0], u)||hits(occ[1], u)) {ok|=c; break;}
                if (r==3) for (Mask v=u; v; v&=v-1) {
                    int j=u^bit(first(v));
                    if (hits(occ[0], j)||hits(occ[1], j)) {ok|=c; break;}
                }
                if (ok&c) break;
            }
        }
        return ok;
    }
    void prep(Mask a, Mask q) {
        if (popcount(a)>=3-U && (n+U!=17||(popcount(a)>=5-U && (a&low)))) {
            bool ok=true;
            for (Mask h:colourings) if (!(a&h)) {ok=false; break;}
            if (ok) {Mask c=n+U==17?approve(a):~Mask(0); if (c) templates.push_back({a, c});}
        }
        if (popcount(a)<6-U) for (; q; q&=q-1) prep(a|bit(first(q)), q&(q-1));
    }
    void restore(int m, Mask x, Mask y, bool edge) {
        Mask small=low&~(x|y);
        if (popcount(small)>6-U||popcount(small)<n-16) return;
        if (n==17&&popcount(x)<2) return;
        bool built=false;
        Mask options=n==17?0:~Mask(0);
        for (Mask p=small; p; p&=p-1) if (!(g[first(p)]&small)) options|=bit(first(p));
        if (!options) return;
        for (auto [a, c]:templates) {
            c&=options; if (!c) continue;
            if (small&~a) continue;
            if (n==17&&!(a&small)) continue;
            if (!built) {
                g[m]=x;
                if (U==2) {g[m+1]=y; if (edge) {g[m]|=bit(m+1); g[m+1]|=bit(m);}}
                for (Mask t=x; t; t&=t-1) g[first(t)]|=bit(m);
                for (Mask t=y; t; t&=t-1) g[first(t)]|=bit(m+1);
                ready=consistent=0;
                built=true;
                whole.clear();
                for (Mask h:colourings) {
                    whole.push_back(h);
                    if (!(h&x)) whole.push_back(h|bit(m));
                    if (U==2&&!(h&y)) {
                        whole.push_back(h|bit(m+1));
                        if (!edge&&!(h&x)) whole.push_back(h|fresh);
                    }
                }
                allowed=small;
                counts[n][1]++;
                if (!good_paths()) break;
                counts[n][2]++;
            }
            test(a|fresh, c);
        }
        if (built) {
            print();
            for (int i=0; i<m; i++) g[i]&=bit(m)-1;
        }
    }
    void run() {
        counts[n+U][0]++;
        all=bit(n)-1; low=ready=consistent=0;
        for (int i=0; i<n; ++i) if (popcount(g[i])<3) low|=bit(i);
        if (popcount(low)>6-U+U*(n/3)||popcount(low)<n+U-16) return;
        if (!good_paths()) return;
        original.clear();
        for (int i=1; i<n; i++) for (Mask v=g[i]&(bit(i)-1); v; v&=v-1) {
            int j=first(v);
            Mask z=g[i]&g[j]&(bit(j)-1);
            if (z) original.push_back(bit(i)|bit(j)|z);
        }
        bases=original;
        colourings.clear(); visit(0,0);
        fresh=0; allowed=low;
        if (!U) {
            counts[n][2]++;
            whole=colourings;
            choose(low, all^low);
            print(); return;
        }
        templates.clear(); prep(0, all);
        if (templates.empty()) return;
        sets.clear();
        for (int i=0; i<n; ++i) {
            far[i]=all&~(g[i]|bit(i));
            for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
        }
        pack(0, all); sets.push_back(0);
        int m=n; n+=U;
        fresh=all^(bit(n)-1); all=bit(n)-1;
        if (U==1) {
            for (Mask x:sets) restore(m, x,0, false);
        }else {
            for (Mask x:sets) for (Mask y:sets) if (x<=y&&popcount(x&y)<=1) {
                restore(m, x, y, false);
                if (!(x&y)) {
                    bool ok=true;
                    for (Mask v=x; v; v&=v-1) if (g[first(v)]&y) ok=false;
                    if (ok) restore(m, x, y, true);
                }
            }
        }
        n=m;
    }
    void show() {
        for (int n=3; n<=18; n++) if (counts[n][0]) {
            cerr<<"n="<<n;
            for (auto x:counts[n]) cerr<<" "<<x;
            cerr<<" +";
            for (auto x:kept[n]) cerr<<" "<<x;
            cerr<<"\n";
            for (int j=3; j<=6; j++) {
                cerr<<j;
                for (auto x:stats[n][j]) cerr<<" "<<x;
                cerr<<"\n";
            }
        }
        cerr<<"t="<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
};
}
int main(int argc, char**argv) {
    assert(argc==4);
    char b[4096]; Gen t;
    t.U=atoi(argv[1]); int lo=atoi(argv[2]), hi=atoi(argv[3]);
    assert(t.U>=0 && t.U<=2 && lo>=3 && lo<=hi && hi<=17 && (hi<17||t.U<2));
    while (fgets(b, sizeof b, stdin)) {
        n=0;
        for (char*x=b; *x; ) {if (*x<=32) {++x; continue;}g[n++]=strtoul(x,&x,10);}
        if (n+t.U>hi) break;
        if (n+t.U<lo) continue;
        t.run();
    }
    W expected[]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,7176,54227,488458,5231704};
    for (int i=lo; i<=hi; i++) assert(t.counts[i][0]==expected[i-t.U]);
    t.show();
    assert(!fflush(stdout));
}
