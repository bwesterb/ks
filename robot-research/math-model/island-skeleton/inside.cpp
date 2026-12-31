// 064d. Test support in R for the outside failure words.
// Build from join.py with assertions enabled.
#include "supports.hpp"
#include <fstream>
#include <numeric>
#include <set>

namespace {
int minLabels=9, minPairs=9, maxPairs=0;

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

struct Inside : SupportGenerator {
    using SupportGenerator::SupportGenerator;
    vector<Mask> words;
    uint64_t emitted=0;
    void finish(int p) override {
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
    readOutside(argv[2]);
    Inside t(30-m,minLabels,minPairs,5);
    while (t.read()) t.prepare();
    assert(std::cin.eof());
    std::cerr << "R " << t.graphs << ' ' << t.supports << ' ' << t.emitted << '\n';
}
