// Final four marks case. Include the same colouring and path tests as 054d.
#define main separation_main
#include "../small-cuts/three_separation.cpp"
#undef main
namespace {
using U=Mask;
int first(U t) { return countr_zero(t); }
U everyone,low;
long long counts[19][4]{};
int checked;

void record(int x,int a,int b,int c) {
    // Letters a,b,c here are j,k,l in the note. Indices >= n are
    // uncovered and will be added to the current covered graph.
    int miss=(b>=n)+(c>=n);
    counts[n][miss]++;
    if (!checked) checked=paths<18>() ? 1 : -1;
    if (checked<0) return;
    cout<<n<<" "<<x<<" "<<a<<" "<<b<<" "<<c;
    for (int i=0; i<n; i++) cout<<" "<<g[i];
    cout<<"\n";
}

void solve() {
    assert(n>=3 && n<=17);
    counts[n][3]++;
    everyone=bit(n)-1;
    low=0;
    checked=0;
    for (int i=0; i<n; i++) if (popcount(g[i])<3) low|=bit(i);
    if (n==17 && popcount(low)>4) return;
    bases.clear();
    colourings.clear();
    for (int i=1; i<n; i++) for (U u=g[i]&(bit(i)-1); u; u&=u-1) {
        int j=first(u);
        U z=g[i]&g[j]&(bit(j)-1);
        if (z) bases.push_back(bit(i)|bit(j)|z);
    }
    visit(0,0);
    // Both b and c covered. Exactly one of them implies a, both
    // exclude a. If both are zero, selecting a implies selecting x.
    for (int b=1; b<n; b++) for (U t=(bit(b)-1)&~g[b]; t; t&=t-1) {
        int c=first(t);
        U S=bit(b)|bit(c);
        if (popcount(low&~S)>2) continue;
        U q=everyone&~(S|g[b]|g[c]);
        for (U h:colourings) {
            if (!(h&S)) continue;
            if ((h&S)==S) q&=~h;
            else q&=h;
            if (!q) break;
        }
        for (; q; q&=q-1) {
            int a=first(q);
            U p=everyone&~(S|g[b]|g[c]|g[a]|bit(a));
            U leftover=low&~(S|bit(a));
            if (leftover) p&=has_single_bit(leftover) ? leftover : 0;
            for (U h:colourings) if ((h&bit(a)) && !(h&S)) p&=h;
            for (; p; p&=p-1) record(first(p),a,b,c);
        }
    }
    // The uncovered marks may always be set to zero.
    if (n<=16) for (int b=0; b<n; b++) {
        U q=everyone&~(bit(b)|g[b]);
        for (U h:colourings) if (h&bit(b)) q&=h;
        for (; q; q&=q-1) {
            int a=first(q);
            U p=everyone&~(bit(a)|bit(b)|g[a]|g[b]);
            for (U h:colourings) if ((h&bit(a)) && !(h&bit(b))) p&=h;
            for (; p; p&=p-1) record(first(p),a,b,n);
        }
    }
    if (n<=15) for (int a=0; a<n; a++) {
        U p=everyone&~(bit(a)|g[a]);
        for (U h:colourings) if (h&bit(a)) p&=h;
        for (; p; p&=p-1) record(first(p),a,n,n+1);
    }
}
}
int main() {
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* t=s; *t;) {
            if (*t<=32) { ++t; continue; }
            assert(n<17 && *t>='0' && *t<='9');
            g[n++]=strtoul(t,&t,10);
        }
        if (n) solve();
    }
    assert(feof(stdin));
    for (int i=3; i<=17; i++) if (counts[i][3])
        cerr<<i<<" "<<counts[i][3]<<" "<<counts[i][0]<<" "
            <<counts[i][1]<<" "<<counts[i][2]<<endl;
}
