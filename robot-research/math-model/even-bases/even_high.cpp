// 057zzap. Generate basis lists with two or three fourfold rays
// and all other rays repeated twice. Emit the ray graphs as graph6.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main

namespace {
constexpr int T = 22;
set<Graph> seen;
uint64_t nodes = 0, total = 0;
int q;

int degree(int i) { return i < 4*q ? 5 : 3; }

void emit(const Graph& g) {
    vector<Mask> sets;
    for (int k=0; k<q; k++) sets.push_back(15u<<(4*k));
    for (int i=1; i<T; i++) for (Mask t=g[i]&(bit(i)-1); t; t&=t-1) {
        int j = first(t);
        if (i<4*q && i/4==j/4) continue;
        sets.push_back(bit(i)|bit(j));
    }
    int n = sets.size();
    assert(n == 33-q);
    string s(1+(n*(n-1)+11)/12, '?');
    s[0] += n;
    for (int i=1,z=0; i<n; i++) for (int j=0; j<i; j++,z++)
        if (sets[i]&sets[j]) s[1+z/6] += 1<<(5-z%6);
    total++;
    cout<<s<<"\n";
}

void visit(const Graph& g) {
    nodes++;
    if (!seen.insert(key(g,T)).second) return;
    int i = 0;
    while (i<T && size_of(g[i])==degree(i)) i++;
    if (i==T) {
        emit(g);
        return;
    }
    // Complete basis i. Each added edge represents one twofold ray.
    auto add = [&](auto&& self, const Graph& z, int j)->void {
        if (size_of(z[i])==degree(i)) {
            visit(z);
            return;
        }
        Mask forbid = z[i] | neighbours(z,z[i]);
        forbid |= neighbours(z,forbid);
        for (int a=j; a<T; a++) if (size_of(z[a])<degree(a) && !(forbid&bit(a))) {
            Graph h = z;
            link(h,i,a);
            self(self,h,a+1);
        }
    };
    add(add,g,i+1);
}
}

int main() {
    for (q=2; q<=3; q++) {
        Graph g{};
        for (int i=0; i<4*q; i++) g[i] = (15u<<(i-i%4))^bit(i);
        seen.clear();
        nodes = total = 0;
        visit(g);
        cerr<<"q "<<q<<" nodes "<<nodes<<" seen "<<seen.size()<<" total "<<total<<"\n";
    }
}
