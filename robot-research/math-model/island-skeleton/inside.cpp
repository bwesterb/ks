// 064d. Test support in R for the outside failure words.
// Build from join.py with assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using namespace std;
using Mask=unsigned;
constexpr Mask bit(int i) { return 1u<<i; }
// Iterate over indices of the set bits, low bit first.
#define FOR(i,set) for (Mask t_##i=(set),i; t_##i && (i=countr_zero(t_##i),true); t_##i&=t_##i-1)
constexpr int N=17;
using Graph=array<Mask,N>;
int cap, minLabels=9, minPairs=9, maxPairs=0;

// Pack the bits of x at positions in mask, retaining their order.
Mask compress(Mask x,Mask mask) {
    Mask answer=0,y=1;
    for (;mask; mask&=mask-1,y<<=1)
        if (x&(mask&-mask)) answer|=y;
    return answer;
}

// Seven choices of axis bits other than 111. For each, the bits
// in the corresponding mask index the at most 32 free-label words.
using Rows=array<Mask,7>;
struct Table {
    set<Rows> distinct;
    vector<Rows> records;
    vector<int> at[7][32];
    int minPairsAbsent=100, minImplications=100, minDouble=100;
    Mask allowed[7]{};

    void put(int ell,const vector<int>& words) {
        int seq[8], perm[256]{};
        iota(seq,seq+ell,0);
        do {
            do {
                Rows r{};
                for (Mask x=1; x<bit(ell); ++x)
                    perm[x]=perm[x&(x-1)]|bit(seq[countr_zero(x)]);
                for (int w:words) r[perm[w]&7]|=bit(perm[w]>>3);
                distinct.insert(r);
            } while (next_permutation(seq+3,seq+ell));
        } while (next_permutation(seq,seq+3));
    }

    void index(int ell) {
        for (const Rows& r:distinct) {
            int id=records.size();
            records.push_back(r);
            // Count absent pairs and implications over all recorded words.
            Mask force[8],absent[8];
            for (int i=0; i<ell; ++i) {
                force[i]=7u&~bit(i);
                absent[i]=bit(i)-1;
            }
            for (int i=0; i<7; ++i) {
                allowed[i]|=r[i];
                FOR(x,r[i]) {
                    at[i][x].push_back(id);
                    Mask m=x*8u+i;
                    FOR(j,m) { force[j]&=m; absent[j]&=~m; }
                }
            }
            int pairs=0,doubleCount=0,implications=0;
            for (int i=0; i<ell; ++i) {
                pairs+=popcount(absent[i]);
                doubleCount+=popcount(force[i])>=2;
                implications+=popcount(force[i]);
            }
            minPairsAbsent=min(minPairsAbsent,pairs);
            minDouble=min(minDouble,doubleCount);
            minImplications=min(minImplications,implications);
        }
        distinct.clear();
    }

    // Is every word supplied by R in a single outside record?
    bool fits(const vector<Mask>& choices,Mask free) const {
        Rows rows{};
        for (Mask u:choices) {
            int b=u&7;
            unsigned h=compress(u>>3,free);
            if (!(allowed[b]&bit(h))) return false;
            rows[b]|=bit(h);
        }
        const vector<int>* smallest=nullptr;
        for (int b=0; b<7; ++b) FOR(x,rows[b])
            if (!smallest || at[b][x].size()<smallest->size()) smallest=&at[b][x];
        assert(smallest);
        for (int t:*smallest) {
            bool ok=true;
            for (int i=0; i<7; ++i) if (rows[i]&~records[t][i]) { ok=false; break; }
            if (ok) return true;
        }
        return false;
    }
};
Table table[8][9];

void readOutside(const char* file) {
    ifstream in(file);
    int q,ell,n;
    while (in>>q>>ell>>n) {
        assert(q>=5 && q<=7 && ell>=3 && ell<=8 && n>=1);
        vector<int> words(n);
        for (int& w:words) {
            in>>w;
            assert(in && 0<=w && unsigned(w)<bit(ell) && (w&7)!=7);
        }
        table[q][ell].put(ell,words);
        minLabels=min(minLabels,ell);
        minPairs=min(minPairs,q);
        maxPairs=max(maxPairs,q);
    }
    assert(in.eof() && minLabels<=8);
    for (q=minPairs; q<=maxPairs; ++q) for (ell=minLabels; ell<=8; ++ell) {
        Table& t=table[q][ell];
        t.index(ell);
        if (!t.records.empty())
            cerr << "records " << q << ' ' << ell << ' ' << t.records.size()
                 << ' ' << t.minPairsAbsent << ' ' << t.minImplications << ' ' << t.minDouble << '\n';
    }
}

struct Inside {
    Graph g{}, far{}, more{};
    Mask low, vertices, rest, selection, axes;
    int n,k;
    vector<Mask> bases,colours,candidates,words;
    vector<pair<int,Mask>> need;
    uint64_t graphs=0, supports=0, emitted=0;

    bool read() {
        string line;
        if (!getline(cin,line)) return false;
        int j=0;
        const char *p=line.data(), *end=p+line.size();
        while (p<end) {
            if (*p==' ') { ++p; continue; }
            assert(j<N);
            auto t=from_chars(p,end,g[j++]);
            assert(t.ec==errc{});
            p=t.ptr;
        }
        n=j;
        assert(3<=n && n<=N);
        return true;
    }

    void colour(Mask chosen,Mask forbidden) {
        Mask u=0;
        for (Mask a:bases) if (!(a&chosen)) {
            Mask b=a&~forbidden;
            if (!b) return;
            if (!u || popcount(b)<popcount(u)) u=b;
        }
        if (!u) { colours.push_back(chosen); return; }
        FOR(i,u) colour(chosen|bit(i),forbidden|g[i]);
    }

    // Neighbours of one new blocker in the covered part.
    void descriptions(Mask left,Mask r) {
        candidates.push_back(r);
        FOR(i,left) descriptions(left&far[i]&(bit(i)-1),r|bit(i));
    }

    void prepare() {
        if (n>cap) return;
        ++graphs;
        vertices=bit(n)-1;
        bases.clear(); colours.clear(); low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])==2) low|=bit(i);
            Mask t=bit(i)|g[i];
            FOR(j,g[i]) {
                t|=g[j];
                if (int(j)<i) FOR(h,g[i]&g[j]&(bit(j)-1))
                    bases.push_back(bit(i)|bit(j)|bit(h));
            }
            far[i]=vertices^t;
        }
        k=bases.size();
        if (k<3 || k>13-minPairs) return;
        colour(0,0);
        for (Mask s:colours) {
            if (popcount(s)<3 || popcount(s)+cap-n<minLabels) continue;
            selection=s;
            rest=vertices^s;
            if (cap==n && (rest&low)) continue;
            Mask possible=s;
            for (Mask c:colours) {
                Mask lost=s&~c;
                if (popcount(lost)+cap-n<3) possible&=~lost;
            }
            if (popcount(possible)<3) continue;
            candidates.clear();
            descriptions(rest,0);
            FOR(i,possible) FOR(j,possible&(bit(i)-1)) FOR(h,possible&(bit(j)-1)) {
                axes=bit(i)|bit(j)|bit(h);
                check();
            }
        }
    }

    void check() {
        need.clear();
        // Nonblockers of degree two must acquire a neighbour.
        FOR(i,low&rest) need.emplace_back(1,bit(i));
        // Any colouring losing an axis blocker must lose at least three
        // members of S. New blockers can be kept unless hit in the core.
        for (Mask c:colours) if ((c&axes)!=axes) {
            int d=3-popcount(selection&~c);
            if (d>0) need.emplace_back(d,c&rest);
        }
        for (int p=max(0,minLabels-popcount(selection)); p<=min(5,cap-n); ++p)
            add(0,p,0);
    }

    void add(int i,int p,int lowIndex) {
        for (auto [d,m]:need) {
            for (int j=0; j<i && d; ++j) d-=bool(m&more[j]);
            if (d>p-i) return;
        }
        if (i==p) { finish(p); return; }
        for (int t=lowIndex; t<int(candidates.size()); ++t) {
            Mask e=candidates[t];
            bool ok=true;
            for (int j=0; j<i; ++j) if (popcount(e&more[j])>=2) { ok=false; break; }
            if (!ok) continue;
            more[i]=e;
            add(i+1,p,t);
        }
    }


    void finish(int p) {
        ++supports;
        Mask extra=(bit(p)-1)<<n, s=selection|extra;
        Mask absent[N],force[N];
        FOR(i,s) { absent[i]=s&(bit(i)-1); force[i]=axes&~bit(i); }
        words.clear();
        for (Mask c:colours) if ((c&axes)!=axes) {
            Mask u=c&selection;
            for (int j=0; j<p; ++j) if (!(more[j]&c)) u|=bit(n+j);
            words.push_back(compress(u,axes)|((u&~axes)<<3));
            FOR(i,u) { absent[i]&=~u; force[i]&=u; }
        }
        int pairs=0,doubleCount=0,implications=0;
        FOR(i,s) {
            if ((force[i]|bit(i))==axes || force[i]==axes) return;
            pairs+=popcount(absent[i]);
            implications+=popcount(force[i]);
            doubleCount+=popcount(force[i])>=2;
        }
        Mask free=selection^axes;
        for (int q=minPairs; q<=maxPairs && k+q<=13; ++q) {
            for (int ell=max(minLabels,3+p); ell<=min(8,popcount(s)); ++ell) {
                Table& f=table[q][ell];
                if (f.records.empty() || pairs<f.minPairsAbsent ||
                    implications<f.minImplications || doubleCount<f.minDouble) continue;
                // All new rays and any remaining degree-two blockers
                // have to be labels. Their only possible extra edges go to O.
                for (Mask w=free;;w=(w-1)&free) {
                    Mask u=w|extra;
                    if (popcount(u)==ell-3 && !(low&free&~w) && f.fits(words,u)) {
                        cout << q << ' ' << n+p << ' ' << k << ' ' << s << ' ' << axes << ' ' << u;
                        for (int i=0; i<n; ++i) cout << ' ' << g[i];
                        for (int j=0; j<p; ++j) cout << ' ' << more[j];
                        cout << '\n';
                        ++emitted;
                    }
                    if (!w) break;
                }
            }
        }
    }
};
}

int main(int argc,char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    assert(argc==3);
    int m=std::stoi(argv[1]);
    assert(m==13 || m==14);
    cap=30-m;
    readOutside(argv[2]);
    Inside t;
    while (t.read()) t.prepare();
    assert(std::cin.eof());
    std::cerr << "R " << t.graphs << ' ' << t.supports << ' ' << t.emitted << '\n';
}
