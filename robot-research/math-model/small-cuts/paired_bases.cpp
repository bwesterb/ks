// 057zzbl. Check a side with at most four outcomes on two
// disjoint bases marked in one of the six- or seven-mark patterns.
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using namespace std;
using Mask=uint32_t;
int first(Mask x) { return countr_zero(x); }
Mask bit(int i) { return Mask(1)<<i; }

int n,type[1<<18];
vector<Mask> sets;
Mask g[18];
uint64_t stats[19][2][5]{};

void emit(int path,int count) {
    ++stats[n][path][count];
    for (int i=0; i<n; i++) cout<<g[i]<<" ";
    cout<<"\n";
}

// The two bases are (i,j,k) and (p,q,h).
void test(Mask R,int i,int j,int k,int p,int q,int h) {
    Mask u=R|bit(k)|bit(h);
    assert(popcount(u)==6);
    int count=popcount(unsigned(type[R]));
    if (k<i && i<j && h<p && p<q && k<h && sets.size()>=9) {
        bool ok=true;
        for (Mask b=u; b; b&=b-1) if (!(g[first(b)]&~u)) ok=false;
        for (int a:{i,j,k}) for (int b:{p,q,h})
            if (!type[u^bit(a)^bit(b)]) ok=false;
        if (ok) emit(0,count);
    }

    // One further basis (i,p,w) joins the two.
    if (!(g[i]&bit(p)) || i>p || k>j || h>q) return;
    Mask w=g[i]&g[p];
    if (!w || (w&u)) return;
    for (int a:{j,k,q,h,first(w)}) if (!(g[a]&~(u|w))) return;
    for (int a:{j,k}) for (int b:{q,h}) if (!type[u^bit(a)^bit(b)]) return;
    emit(1,count);
}

void consider(Mask R) {
    if (popcount(unsigned(type[R]))>4) return;
    for (Mask z=R; z; z&=z-1) {
        int i=first(z);
        for (Mask v=R&g[i]; v; v&=v-1) {
            int j=first(v);
            Mask x=g[i]&g[j],Q=R^bit(i)^bit(j);
            if (!x || (x&R)) continue;
            for (Mask a=Q; a; a&=a-1) {
                int p=first(a),q=first(Q^bit(p));
                if (!(g[p]&bit(q))) continue;
                Mask y=g[p]&g[q];
                if (!y || (y&(R|x))) continue;
                test(R,i,j,first(x),p,q,first(y));
            }
        }
    }
}
} // namespace

int main() {
    int count,legal;
    while (cin>>n>>count) {
        assert(5<=n && n<=18 && count>0);
        sets.resize(count);
        for (int j=0; j<n; j++) cin>>g[j];
        for (auto& q:sets) {
            cin>>q;
            assert(cin && popcount(q)==4 && !(q>>n));
            cin>>type[q]>>legal;
            assert(cin && type[q]>0 && !(type[q]&~legal));
        }
        if (count>=4) for (auto q:sets) consider(q);
        for (auto p:sets) type[p]=0;
    }
    assert(cin.eof());
    for (int i=1; i<=18; i++) for (int j=0; j<2; j++) for (int k=1; k<=4; k++)
        if (stats[i][j][k]) cerr<<i<<" "<<j<<" "<<k<<" "<<stats[i][j][k]<<"\n";
}
