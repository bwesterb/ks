// 057zzbr. Generate side B with its possible copy. The covered
// graph generator through 16 supplies the input. The large-side
// program also uses the type tables below.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"

namespace {
bool prescribe[65536],rich[65536];
Mask ones[4]{};

void initialise_four() {
    for (int j=0; j<4; ++j) for (int i=0; i<16; ++i)
        if (i&bit(j)) ones[j]|=bit(i);
    for (Mask t=0; t<65536; ++t) {
        bool ok=true;
        for (int j=0; j<4; ++j) {
            if (!(t&ones[j])) ok=false;
            for (int k=0; k<j; ++k) if (!(t&~(ones[j]|ones[k]))) ok=false;
        }
        if (!ok) continue;
        prescribe[t]=true;
        for (int j=0; j<4; ++j) {
            Mask z=(t&~ones[j])|((t&ones[j])>>bit(j));
            if (popcount(z)<4) ok=false;
        }
        rich[t]=ok && odd_cover(t);
    }
}
} // namespace

#ifndef KS_FOUR_CROSSING_TABLES
namespace {
vector<Mask> whole;
array<Mask,4> oldsets;
uint64_t counts[17][5]{};

void test(Mask C,int u) {
    Mask copies=0,legal=65535;
    for (Mask q=C; q; q&=q-1) {
        int i=first(q),a=popcount(C&(bit(i)-1));
        if (popcount(g[i])==2 && (g[first(g[i])]&g[i])) copies|=bit(i);
        for (Mask p=g[i]&C&(bit(i)-1); p; p&=p-1) {
            int j=first(p),b=popcount(C&(bit(j)-1));
            if (g[i]&g[j]&C) return;
            legal&=~(ones[a]&ones[b]);
        }
    }
    Mask D=65535;
    for (Mask h:whole) D&=~bit(project(h,C));
    if (!rich[D] || !rich[65535^D] || !prescribe[D&legal]) return;

    // Deleting an unmarked vertex allows agreement with the other
    // side while retaining every edge among the marks.
    for (Mask q=all^C; q; q&=q-1) {
        int i=first(q);
        if (!(ready&bit(i))) deletions(i);
        bool ok=false;
        for (Mask h:gone[i]) if (bit(project(h,C))&D&legal) { ok=true; break; }
        if (!ok) return;
    }
    if (!good_paths()) return;
    ++counts[n][u];
    cout<<n<<" "<<u<<" "<<C<<" "<<D<<" "<<copies;
    for (int i=0; i<n; ++i) cout<<" "<<g[i];
    cout<<"\n";
}

void choose_marks(Mask C,Mask q,int k,int u) {
    if (!k) { test(C,u); return; }
    while (popcount(q)>=k && consistent>=0) {
        int i=first(q);
        q&=q-1;
        choose_marks(C|bit(i),q,k-1,u);
    }
}

// Restore the uncovered marks. When all four are uncovered,
// none of their mutual edges is possible.
void restore(int m,int u,Mask need) {
    Mask fresh=bit(m+u)-bit(m);
    all=bit(m+u)-1;
    n=m+u;
    for (int i=0; i<u; ++i) for (Mask q=oldsets[i]; q; q&=q-1)
        g[first(q)]|=bit(m+i);
    int limit=u==4 ? 1 : 1<<(u*(u-1)/2);
    for (int e=0; e<limit; ++e) {
        int j=0;
        for (int h=0; h<u; ++h) g[m+h]=oldsets[h];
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
        whole.clear();
        for (Mask z=fresh;; z=(z-1)&fresh) {
            Mask off=0;
            for (Mask p=z; p; p&=p-1) off|=g[first(p)];
            if (!(z&off)) for (Mask h:colourings) if (!(h&off)) whole.push_back(z|h);
            if (!z) break;
        }
        choose_marks(fresh|need,(bit(m)-1)^need,4-u-popcount(need),u);
    }
    n=m;
    all=bit(m)-1;
    for (int i=0; i<n; ++i) g[i]&=all;
}

void bundles(int m,int u,int j,Mask need,Mask prev) {
    assert(j<=u && u<=4);
    if (popcount(need)>4-u+(u-j)*(m/3)) return;
    if (j==u) { restore(m,u,need); return; }
    for (Mask p:sets) {
        if (p<prev || (u==4 && !p)) continue;
        bool ok=true;
        for (int k=0; k<j && ok; ++k) {
            if (popcount(oldsets[k]&p)>1) ok=false;
            if (u==4) for (Mask s:colourings) if (!(s&(oldsets[k]|p))) {
                ok=false;
                break;
            }
        }
        if (!ok) continue;
        oldsets[j]=p;
        bundles(m,u,j+1,need&~p,p);
    }
}

void solve_four() {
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
    if (popcount(low)<=4) {
        whole=colourings;
        choose_marks(low,all^low,4-popcount(low),0);
    }
    if (n>=16 || !good_paths()) return;
    sets.clear();
    pack(0,all);
    for (int u=1; u<=4 && n+u<=16; ++u) {
        if (u==2) sets.push_back(0);
        bundles(n,u,0,low,0);
    }
}
} // namespace

int main() {
    initialise_four();
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* x=s; *x;) {
            if (*x<=32) { ++x; continue; }
            assert(n<16 && *x>='0' && *x<='9');
            g[n++]=strtoul(x,&x,10);
        }
        if (n) {
            ++seen[n];
            solve_four();
        }
    }
    assert(feof(stdin));
    uint64_t expected[17]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,
                           7176,54227,488458};
    for (int i=3; i<=16; ++i) {
        assert(seen[i]==expected[i]);
        for (int j=0; j<=4; ++j)
            if (counts[i][j]) cerr<<i<<" "<<j<<" "<<counts[i][j]<<"\n";
    }
}
#endif
