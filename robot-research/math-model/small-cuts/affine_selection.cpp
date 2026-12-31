// 057zzbp. The input is low_degree_mates --list 17.
// Use the selection recursion and path test from 054d.
#define main unused_separation_main
#include "three_separation.cpp"
#undef main

namespace {
using Vector=array<long long,17>;
struct Pivots {
    int r=0,where[17];
    Vector row[17];

    // Unit pivots only. Skipping a row can only underestimate
    // the dimension certified by a unit minor.
    bool insert(Vector v) {
        for (int j=0; j<r; ++j) if (long long t=v[where[j]]) {
            for (int i=0; i<n; ++i) {
                v[i]-=t*row[j][i];
                assert(abs(v[i])<=1000000000);
            }
        }
        for (int i=0; i<n; ++i) if (abs(v[i])==1) {
            where[r]=i;
            for (int z=0; z<n; ++z) row[r][z]=v[i]*v[z];
            ++r;
            return true;
        }
        return false;
    }
};

uint64_t total[18][4]{};
void solve_affine() {
    bases.clear();
    colourings.clear();
    int t=0;
    for (int i=1; i<n; ++i) for (Mask p=g[i]&(bit(i)-1); p; p&=p-1) {
        int j=countr_zero(p);
        Mask z=g[i]&g[j]&(bit(j)-1);
        if (!z) continue;
        Mask b=bit(i)|bit(j)|z;
        bases.push_back(b);
        ++t;
    }
    // Peel rows with a private coordinate. The private columns
    // of a complete peeling form a unit triangular minor.
    assert(t<31);
    Mask left=bit(t)-1;
    while (left) {
        Mask used=0,repeat=0;
        for (Mask p=left; p; p&=p-1) {
            Mask b=bases[countr_zero(p)];
            repeat|=used&b;
            used|=b;
        }
        if (used==repeat) break;
        for (Mask p=left; p; p&=p-1)
            if (bases[countr_zero(p)]&~repeat) left^=bit(countr_zero(p));
    }
    visit(0,0);
    Pivots differences;
    for (Mask h:colourings) {
        Vector v{};
        for (int i=0; i<n; ++i) v[i]=int(h>>i&1)-int(colourings[0]>>i&1);
        if (differences.insert(v) && differences.r+t==n && !left) return;
    }
    auto& count=total[n];
    ++count[0];
    if (!paths<17>()) return;
    ++count[1];
    cosine::Test intervals;
    if (intervals.refuted(n,g,5)) return;
    ++count[2];
    assert(!left);
    cout<<n<<" "<<t<<" "<<differences.r;
    for (int i=0; i<n; ++i) cout<<" "<<g[i];
    cout<<"\n";
}
} // namespace

int main() {
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* x=s; *x;) {
            if (*x<=32) { ++x; continue; }
            assert(n<17 && *x>='0' && *x<='9');
            g[n++]=strtoul(x,&x,10);
        }
        if (n) {
            ++seen[n];
            solve_affine();
        }
    }
    assert(feof(stdin));
    uint64_t expected[18]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,
                           7176,54227,488458,5231704};
    for (int i=3; i<=17; ++i) {
        assert(seen[i]==expected[i]);
        if (total[i][0])
            cerr<<i<<" "<<total[i][0]<<" "<<total[i][1]<<" "<<total[i][2]<<"\n";
    }
}
