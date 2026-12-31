// 059. Look for prescribed forbidden pairs of ones in at most 16 or 17 real rays.
// A successful test is only necessary. A skipped case has a colouring or
// violates one of the conditions proved in the note.
#include <algorithm>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using Mask = unsigned;
constexpr Mask bit(int i) { return 1u << i; }
#define FOR(i,mask) for(Mask t_##i=(mask),i; t_##i && (i=countr_zero(t_##i),true); t_##i&=t_##i-1)

namespace {
#ifdef KS_ORDER31
constexpr int N=17;
#else
constexpr int N=16;
#endif
Mask g[N]{}, nearby[N]{};
vector<Mask> bases, colours;
int m;

void colour(Mask yes, Mask no) {
    Mask options=0;
    for (Mask t:bases) if (!(t&yes)) {
        Mask h=t&~no;
        if (!h) return;
        if (!options || popcount(h)<popcount(options)) options=h;
    }
    if (!options) { colours.push_back(yes); return; }
    FOR(x,options) colour(yes|bit(x),no|g[x]);
}

// The first m candidates are actual vertices of g. A later one
// describes a possible terminal outside every triangle, by its
// neighbourhood in g. 'live' records colourings allowing it to be one.
struct Candidate {
    Mask neighbours;
    bitset<1024> live;
    vector<int> incompatible;
};
vector<Candidate> cand;

void outside(Mask d, Mask free) {
    if (d) {
        Candidate a{};
        a.neighbours=d;
        for (int i=0;i<int(colours.size());i++)
            if (!(colours[i]&d)) a.live.set(i);
        if (a.live.any()) cand.push_back(std::move(a));
    }
    FOR(i,free) outside(d|bit(i),free&(bit(i)-1)&~nearby[i]);
}

bool prepare() {
    colours.clear();
    colour(0,0);
    assert(colours.size()<=1024);
    cand.clear();
    for (int i=0;i<m;i++) {
        Candidate a{};
        a.neighbours=g[i];
        nearby[i]=bit(i)|g[i];
        FOR(j,g[i]) nearby[i]|=g[j];
        for (int j=0;j<int(colours.size());j++)
            if (colours[j]&bit(i)) a.live.set(j);
        if (a.live.none()) return false;
        cand.push_back(std::move(a));
    }
    if (m<N) outside(0,bit(m)-1);

    // Nonperpendicular candidates that cannot both be one.
    for (int j=0;j<int(cand.size());j++) for (int i=0;i<j;i++) {
        if (i<m && (cand[j].neighbours&bit(i))) continue;
        if (i>=m && (m==N-1 || popcount(cand[j].neighbours&cand[i].neighbours)>1)) continue;
        if ((cand[j].live&cand[i].live).any()) continue;
        cand[i].incompatible.push_back(j);
        cand[j].incompatible.push_back(i);
    }
    return true;
}

struct Pattern {
    int n;
    Mask allowed[7], contacts[7], required[7];
    int seq[7], use[7];

    void order() {
        Mask placed=0;
        for (int i=0;i<n;i++) required[i]=contacts[i]&~allowed[i];
        for (int d=0;d<n;d++) {
            int top=-1,best=-1;
            FOR(i,(bit(n)-1)&~placed) {
                int score=16*popcount(required[i]&placed)+popcount(required[i]);
                if (score>top) { top=score; best=i; }
            }
            assert(d==0 || top>=16);
            placed|=bit(best);
            seq[d]=best;
        }
    }

    bool fits(int j,int b,Mask placed) const {
        FOR(k,placed) {
            int x=min(use[k],b), y=max(use[k],b);
            if (x<m && x==y) return false;
            Mask dx=cand[x].neighbours, dy=cand[y].neighbours;
            bool adjacent=x<m && (dy&bit(x));
            if (adjacent && (contacts[j]&bit(k))) return false;
            if (x>=m && popcount(dx&dy)>1) return false;
            if (adjacent || (allowed[j]&bit(k))) continue;
            if ((cand[x].live&cand[y].live).none()) continue;
            // A common colouring forces direct adjacency. Both must
            // be outside, where a new edge creates no short cycle.
            if (x<m || (contacts[j]&bit(k)) || (dx&dy)) return false;
            FOR(i,dx) if (g[i]&dy) return false;
        }
        return true;
    }

    bool search(int d, Mask placed, int left) {
        if (d==n) return true;
        int j=seq[d];
        auto choose=[&](int a) {
            if (a>=m && !left) return false;
            if (!fits(j,a,placed)) return false;
            use[j]=a;
            return search(d+1,placed|bit(j),left-int(a>=m));
        };
        if (!d) {
            for (int a=0;a<int(cand.size());a++) if (choose(a)) return true;
        } else {
            // At least one required neighbour is already assigned.
            int peer=use[countr_zero(required[j]&placed)];
            for (int a:cand[peer].incompatible) if (choose(a)) return true;
        }
        return false;
    }
};
}

int main() {
    string s;
    vector<Pattern> patterns;
    while (getline(cin,s) && s!="*") {
        istringstream input(s);
        Pattern x{};
        input>>x.n;
        assert(x.n>=5 && x.n<=7);
        for (int i=0;i<x.n;i++) input>>x.allowed[i];
        for (int i=0;i<x.n;i++) input>>x.contacts[i];
        assert(input);
        x.order();
        patterns.push_back(x);
    }
    assert(patterns.size()==15);
    int seen=0;
    while (getline(cin,s)) {
        istringstream input(s);
        m=0;
        Mask v;
        while (input>>v) { assert(m<N); g[m++]=v; }
        ++seen;
        bases.clear();
        for (int i=0;i<m;i++) FOR(j,g[i]&(bit(i)-1)) FOR(l,g[i]&g[j]&(bit(j)-1))
            bases.push_back(bit(i)|bit(j)|bit(l));
        if (bases.size()<4 || !prepare()) continue;
        for (auto& t:patterns) if (t.search(0,0,N-m)) {
            cout<<s<<'\n';
            break;
        }
    }
    cout<<"count "<<seen<<'\n';
}
