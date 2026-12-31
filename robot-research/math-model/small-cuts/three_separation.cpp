// Read low_degree_mates --list 18. Print marked graphs for three_separation.py.
// With --glued, read unions of surviving sides and test their real geometry.
#include "../squared_intervals.hpp"
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using namespace std;
using cosine::Mask;
using cosine::bit;
int n;
Mask g[31];
vector<Mask> bases, colourings;

void visit(Mask ones, Mask off, size_t i=0) {
    while (i<bases.size() && (ones&bases[i])) ++i;
    if (i==bases.size()) {
        colourings.push_back(ones);
        return;
    }
    for (Mask p=bases[i]&~off; p; p&=p-1) {
        int x=countr_zero(p);
        visit(ones|bit(x),off|g[x],i+1);
    }
}

// Use just the consistency step of 057zzaj. Degree two is allowed.
using Word=uint64_t;
struct Digits {int a,b,f;};
template<int N> bool paths() {
    constexpr int W=1+N*(N-1)/2;
    using Row=array<Word,(W+63)/64>;
    Row table[W];
    bool used[W]{};
    int pair[N][N]{};
    int count=0;
    Digits p[N][N]{};
    assert(n<=N);
    for (int x=0;x<n;x++) for (Mask m=g[x];m;m&=m-1)
        for (Mask r=m&(m-1);r;r&=r-1) {
            int i=countr_zero(m),j=countr_zero(r);
            assert(!pair[i][j]);
            pair[i][j]=pair[j][i]=++count;
        }
    auto insert=[&](int a,int b,int c,int d,int f) {
        Row r{};
        r[0]=f;
        for (int i:{a,b,c,d}) if (i) r[i>>6]^=Word(1)<<(i&63);
        for (int z=count>>6;z>=0;--z) while (r[z]) {
            int e=64*z+63-countl_zero(r[z]);
            if (e==0) return false;
            if (!used[e]) {
                used[e]=true;
                table[e]=r;
                return true;
            }
            for (int j=0;j<=z;++j) r[j]^=table[e][j];
        }
        return true;
    };
    for (int x=0;x<n;x++) for (Mask t=g[x]&(bit(x)-1);t;t&=t-1) {
        int y=countr_zero(t);
        for (Mask m=g[x]&~bit(y);m;m&=m-1)
            for (Mask u=g[y]&~bit(x);u;u&=u-1) {
                int i=countr_zero(m),j=countr_zero(u);
                int a=pair[i][y],b=pair[x][j],f=(i>y)^(x>j);
                auto [c,d,r]=p[i][j];
                if (c||i==j) {
                    if (!insert(a,b,c,d,r^f)) return false;
                } else p[i][j]=p[j][i]={a,b,f};
            }
    }
    return true;
}

uint64_t seen[19]{}, tested[19]{}, survivors[19]{};
unsigned type(int i,int j,int k) {
    unsigned code=0;
    for (Mask c:colourings)
        code|=1u<<(4*((c>>i)&1)+2*((c>>j)&1)+((c>>k)&1));
    return code;
}

void emit(char mark,int i,int j,int k,unsigned code) {
    cout<<mark<<" "<<i<<" "<<j<<" "<<k<<" "<<code;
    for (int x=0;x<n;++x) cout<<" "<<g[x];
    cout<<"\n";
}

void inspect() {
    assert(n>=3 && n<=18);
    ++seen[n];
    Mask must=0;
    for (int i=0;i<n;++i) if (popcount(g[i])<3) must|=bit(i);
    // Equality pairs through 17 have no degree restriction.
    if (n==18 && popcount(must)>3) return;
    bases.clear();
    colourings.clear();
    for (int i=1;i<n;++i) for (Mask m=g[i]&(bit(i)-1);m;m&=m-1) {
        int j=countr_zero(m);
        Mask y=g[i]&g[j]&(bit(j)-1);
        if (y) bases.push_back(bit(i)|bit(j)|y);
    }
    visit(0,0);
    bool passed=false;
    for (int i=1;i<n;++i) for (int j=0;j<i;++j) {
        if (g[i]&bit(j)) continue;
        Mask m=bit(i)|bit(j);
        Mask p=(bit(j)-1)&~(g[i]|g[j]); // k<j<i and independent
        Mask q=must&~m;
        if (q) p&=has_single_bit(q)?q:0;
        Mask noConstant=p,noSingleton=p;
        bool equal=n<=17;
        for (Mask c:colourings) {
            Mask a=c&m;
            if (!a) {noSingleton&=~c; noConstant&=c;}
            else if (a!=m) {noSingleton&=c; equal=false;}
            else noConstant&=~c;
            if (!(noConstant|noSingleton) && !equal) break;
        }
        if (!(noConstant|noSingleton) && !equal) continue;
        Mask save=0;
        for (Mask v=noConstant|noSingleton;v;v&=v-1) {
            int k=countr_zero(v);
            if (g[i]&g[j]&g[k]) continue; // coplanar
            unsigned code=type(i,j,k);
            if (n<=16 || ((noSingleton&bit(k)) && !(code&128))
                || popcount(code&104u)<2) save|=bit(k);
        }
        if (!save && !equal) continue;
        if (!passed) {
            cosine::Test test;
            ++tested[n];
            if (!paths<18>() || test.refuted(n,g,5)) return;
            passed=true;
            ++survivors[n];
        }
        if (equal) emit('E',i,j,0,0);
        for (Mask v=save;v;v&=v-1) {
            int k=countr_zero(v);
            unsigned code=type(i,j,k);
            if (noSingleton&bit(k)) emit('A',i,j,k,code);
            if (noConstant&bit(k)) emit('B',i,j,k,code);
        }
    }
}
} // namespace

int main(int argc,char** argv) {
    bool glued=argc==2 && !strcmp(argv[1],"--glued");
    assert(argc==1 || glued);
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* t=s;*t;) {
            if (*t<=32) {++t;continue;}
            assert(n<31 && *t>='0' && *t<='9');
            g[n++]=strtoul(t,&t,10);
        }
        if (!n) continue;
        if (glued) {
            cosine::Test test;
            cout<<(!paths<31>() ? 'P' : test.refuted(n,g,11) ? 'I' : '?')<<"\n";
        } else inspect();
    }
    assert(feof(stdin));
    if (!glued) for (int i=3;i<=18;i++) if (seen[i])
        cerr<<i<<" "<<seen[i]<<" "<<tested[i]<<" "<<survivors[i]<<"\n";
}
