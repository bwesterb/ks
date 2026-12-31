// 056bb. Prescribe X on every connected ordinary component and the remaining loose bases.
// Input is produced by active_components.py.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

using namespace std;
using Mask = unsigned;
constexpr Mask bit(int i) { return Mask(1)<<i; }
inline int first(Mask x) { return __builtin_ctz(x); }
inline int size_of(Mask x) { return __builtin_popcount(x); }

struct Counts {
    long long cases=0, graphs=0, nodes=0, checks=0;
};
Counts totals[7][4];
cosine::Test tester;
#ifdef KS_ACTIVE_SUPPORT
#include "active_support.hpp"
support::Test supports;
#endif

struct Search {
    // Number the ordinary rays first, then the private slots in the
    // component, the loose bases and the pole X.
    int ncore, nloose, shared, offset, pole, b, pairs;
    Mask core, ordinary, loose, active, required, bases[6];
    Mask g[24]{}, extra[24]{}, ban[13]{};
    int k[24]{}, limit[24]{}, used[4], mode[13];
    vector<Mask> left, right;
    vector<vector<Mask>> relax_left, relax_right;
    vector<array<Mask,8192>> symmetries;
    vector<array<int,12>> orders;
    Counts& total;

    Search(int tag,int ncore,int shared,int b) : ncore(ncore), nloose(9-ncore),
        shared(shared), b(b), total(totals[tag][b]) {
        offset=3*ncore-shared;
        pole=offset+3*nloose;
        core=bit(offset)-1;
        ordinary=bit(shared)-1;
        loose=bit(pole)-1-core;
        assert(offset<=13 && pole<24);
        ++total.cases;
    }

    void edge(int i,int j) {
        g[i]|=bit(j);
        g[j]|=bit(i);
    }

    void triple(int i,int j,int h) {
        edge(i,j);
        edge(i,h);
        edge(j,h);
    }

    void add(int i,int j) {
        edge(i,j);
        extra[i]|=bit(j);
        extra[j]|=bit(i);
        k[i]+=1+(j<shared);
        k[j]+=1+(i<shared);
    }

    void undo(int i,int j) {
        k[i]-=1+(j<shared);
        k[j]-=1+(i<shared);
        extra[i]^=bit(j);
        extra[j]^=bit(i);
        g[i]^=bit(j);
        g[j]^=bit(i);
    }

    bool legal(int i,int j) const {
        for(int x:{i,j}) {
            if(k[x]>limit[x]) return false;
            for(Mask a=extra[x];a;a&=a-1)
                if(k[first(a)]+k[x]>8) return false;
        }
        return true;
    }

    // Only the loose bases are involved here.
    void choices(int i=0,Mask sel=0) {
        if(i==nloose) {
            right.push_back(sel);
            return;
        }
        for(int a=offset+3*i;a<offset+3*i+3;a++)
            if((active&bit(a)) && !(g[a]&sel)) choices(i+1,sel|bit(a));
    }

    // Every order attaining the least loose record is retained.
    bool canonical() {
        int perm[4]={0,1,2,3};
        bool initial=true;
        array<int,12> record{};
        orders.clear();
        do {
            if(pairs<nloose && *min_element(perm+pairs,perm+nloose)<pairs) continue;
            array<int,12> image{},order{};
            for(int i=0;i<nloose;i++) {
                for(int j=0;j<3;j++) {
                    int z=offset+3*perm[i]+j, q=0;
                    for(int l=0;l<nloose;l++)
                        if(extra[z]&(7u<<(offset+3*perm[l]))) q|=bit(l);
                    image[3*i+j]=q;
                    order[3*i+j]=z;
                }
                for(int a=3*i;a<3*i+3;a++) for(int d=a+1;d<3*i+3;d++) {
                    if(image[d]<image[a]) {
                        swap(image[d],image[a]);
                        swap(order[d],order[a]);
                    }
                }
            }
            if(initial) {
                record=image;
                initial=false;
            } else if(image<record) return false;
            if(image==record) orders.push_back(order);
        } while(next_permutation(perm,perm+nloose));
        return true;
    }

    // Automorphisms of the component with P and its internal edges marked.
    void mappings(int i,Mask todo,Mask excluded) {
        if(!todo) {
            array<Mask,8192> table{};
            for(Mask z=1;z<=core;z++)
                table[z]=table[z&(z-1)]|bit(mode[first(z)]);
            symmetries.push_back(table);
            return;
        }
        for(Mask a=todo;a;a&=a-1) {
            int j=first(a);
            if((i<shared)!=(j<shared) || size_of(g[i])!=size_of(g[j]) ||
               !!(excluded&bit(i))!=!!(excluded&bit(j))) continue;
            bool ok=true;
            for(int l=0;l<i;l++) {
                if(!!(g[i]&bit(l))!=!!(g[j]&bit(mode[l])) ||
                   !!(extra[i]&bit(l))!=!!(extra[j]&bit(mode[l]))) ok=false;
            }
            if(ok) {
                mode[i]=j;
                mappings(i+1,todo^bit(j),excluded);
            }
        }
    }

    bool least_crossings() const {
        // Sort previously unused slots by their crossing masks.
        for(int j=offset;j<pole;j++)
            if((j-offset)%3 && !(extra[j]&loose) && !(extra[j-1]&loose)
               && (extra[j-1]&core)>(extra[j]&core)) return false;
        array<Mask,12> record{};
        bool initial=true;
        for(auto& order:orders) for(auto& table:symmetries) {
            array<Mask,12> image{};
            for(int j=0;j<3*nloose;j++) image[j]=table[extra[order[j]]&core];
            for(int i=0;i<3*nloose;i+=3) {
                int j=i;
                while(j<i+3 && !(extra[order[j]]&loose)) j++;
                sort(image.begin()+i,image.begin()+j);
            }
            if(initial) {
                record=image;
                initial=false;
            } else if(image<record) return false;
        }
        return true;
    }

    bool refuted() const {
#ifdef KS_ACTIVE_SUPPORT
        if(supports.refuted(pole+1,g,64)) return true;
#endif
        // Test a degree order first. Relabelling changes the order of interval splits.
        int order[24],inverse[24];
        Mask relabelled[24]{};
        for(int i=0;i<=pole;i++) order[i]=i;
        sort(order,order+pole+1,[&](int i,int j) {
            return size_of(g[i])<size_of(g[j]);
        });
        for(int i=0;i<=pole;i++) inverse[order[i]]=i;
        for(int i=0;i<=pole;i++) for(Mask t=g[order[i]];t;t&=t-1)
            relabelled[i]|=bit(inverse[first(t)]);
        return tester.refuted(pole+1,relabelled,6) || tester.refuted(pole+1,g,64);
    }

    bool compatible(const vector<Mask>& A,const vector<Mask>& B) const {
        for(Mask s:A) {
            Mask blocks=0;
            for(Mask a=s;a;a&=a-1) blocks|=g[first(a)];
            for(Mask l:B) if(!(l&blocks)) return true;
        }
        return false;
    }

    // In a minimal obstruction every extra pair can be the only conflict.
    bool minimal() const {
        for(int i=0;i<offset;i++) for(Mask r=extra[i]&loose;r;r&=r-1) {
            int j=first(r);
            bool witness=false;
            for(Mask s:left) if(s&bit(i)) {
                Mask blocks=0;
                for(Mask t=s;t;t&=t-1) {
                    int x=first(t);
                    blocks|=g[x]^(x==i ? bit(j) : 0);
                }
                for(Mask l:right) if(!(l&blocks)) {
                    witness=true;
                    break;
                }
                if(witness) break;
            }
            if(!witness) return false;
        }
        for(auto& x:relax_left) if(!compatible(x,right)) return false;
        for(auto& x:relax_right) if(!compatible(left,x)) return false;
        return true;
    }

    // Endpoints at distance two or three cannot form an extra pair.
    Mask incompatible(int i) const {
        Mask bad=g[i];
        for(Mask a=g[i];a;a&=a-1) {
            int j=first(a);
            bad|=g[j];
            for(Mask r=g[j];r;r&=r-1) bad|=g[first(r)];
        }
        return bad;
    }

    void solve() {
        ++total.nodes;
        Mask need=0, open=0;
        for(Mask t=active;t;t&=t-1) {
            int i=first(t);
            if(!extra[i]) need|=bit(i);
            if(k[i]>=limit[i]) continue;
            bool can=true;
            for(Mask a=extra[i];a;a&=a-1)
                if(k[first(a)]+k[i]>=8) can=false;
            if(can) open|=bit(i);
        }
        need&=required;
        if(need&~open) return;
        Mask allow[13]{}, uncovered=need&loose;
        for(Mask v=core&active&open;v;v&=v-1) {
            int i=first(v);
            allow[i]=open&loose&~(ban[i]|incompatible(i));
            uncovered&=~allow[i];
            if(!allow[i] && (need&bit(i))) return;
        }
        if(uncovered) return;

        // Find an unblocked pair of choices, preferring small branches.
        Mask s0=0,l0=0;
        int best=99;
        for(Mask s:left) {
            Mask blocked=0;
            for(Mask x=s;x;x&=x-1) blocked|=g[first(x)];
            for(Mask l:right) if(!(l&blocked)) {
                int count=0;
                for(Mask x=s;x;x&=x-1) count+=size_of(allow[first(x)]&l);
                if(!count) return;
                if(count<best) {
                    best=count;
                    s0=s;
                    l0=l;
                }
                if(best==1) break;
            }
            if(best==1) break;
        }
        if(!s0) {
            if(need || !minimal() || !least_crossings()) return;
            ++total.checks;
            if(refuted()) return;
            for(int a=0;a<=pole;a++) cerr<<g[a]<<" ";
            cerr<<"\n";
            assert(false && "Unresolved graph");
        }
        // Each solution is considered at its first crossing from s0 to l0.
        for(Mask a=s0;a;a&=a-1) {
            int i=first(a);
            for(Mask r=allow[i]&l0;r;r&=r-1) {
                int j=first(r);
                add(i,j);
                if(legal(i,j)) solve();
                undo(i,j);
                ban[i]|=bit(j);
            }
        }
        for(Mask a=s0;a;a&=a-1) ban[first(a)]^=allow[first(a)]&l0;
    }

    void fill_loose(int i=0,int j=0) {
        if(i==nloose) {
            if(!canonical()) return;
            ++total.graphs;
            right.clear();
            choices();
            relax_right.clear();
            for(int x=offset;x<pole;x++) for(Mask r=extra[x]&(bit(x)-1);r;r&=r-1) {
                int z=first(r);
                vector<Mask> saved;
                swap(saved,right);
                g[x]^=bit(z);
                g[z]^=bit(x);
                choices();
                edge(x,z);
                swap(saved,right);
                relax_right.push_back(move(saved));
            }
            solve();
            return;
        }
        if(j==i) {
            fill_loose(i+1,0);
            return;
        }
        fill_loose(i,j+1);
        for(int a=offset+3*i;a<offset+3*i+3 && a<=used[i];a++) if(active&bit(a)) {
            Mask bad=incompatible(a);
            for(int v=offset+3*j;v<offset+3*j+3 && v<=used[j];v++) {
                if(!(active&bit(v)) || (bad&bit(v))) continue;
                int u=used[i], w=used[j];
                used[i]=max(used[i],a+1);
                used[j]=max(used[j],v+1);
                add(a,v);
                if(legal(a,v)) fill_loose(i,j+1);
                undo(a,v);
                used[i]=u;
                used[j]=w;
            }
        }
    }

    void run(const int triples[][3],Mask excluded,const vector<pair<int,int>>& inside) {
        for(int j=0;j<ncore;j++) {
            auto [a,d,i]=triples[j];
            triple(a,d,i);
            bases[j]=bit(a)|bit(d)|bit(i);
        }
        pairs=b-size_of(excluded);
        assert(0<=pairs && pairs<=3);
        for(int j=0;j<nloose;j++) {
            int i=offset+3*j;
            triple(i,i+1,i+2);
            used[j]=i+(j<pairs);
            if(j<pairs) excluded|=bit(i);
        }
        active=bit(pole)-1-excluded;
        for(Mask a=excluded;a;a&=a-1) edge(pole,first(a));
        required=active&~ordinary;
        for(int i=0;i<ncore;i++) if(size_of(bases[i]&ordinary)==1) required|=bases[i]&ordinary;

        for(int i=0;i<pole;i++) {
            k[i]=size_of(g[i]&ordinary);
            limit[i]=5-(1+(i<shared))+!!(g[i]&excluded);
        }
        for(auto [i,j]:inside) {
            add(i,j);
            if(!legal(i,j)) return;
        }
        relax_left.resize(inside.size());
        for(Mask s=0;s<=core;s++) if(!(s&excluded)) {
            bool exact=true;
            for(int j=0;j<ncore;j++) if(size_of(s&bases[j])!=1) exact=false;
            if(!exact) continue;
            int count=0, which=0;
            for(int l=0;l<int(inside.size());l++) {
                auto [i,j]=inside[l];
                if((s&bit(i)) && (s&bit(j))) {
                    count++;
                    which=l;
                }
            }
            if(!count) left.push_back(s);
            if(count==1) relax_left[which].push_back(s);
        }
        mappings(0,core,excluded);
        assert(!symmetries.empty());
        fill_loose();
    }
};

int main() {
#ifdef NDEBUG
    return 2;
#endif
    int tag,ncore,shared,b,inputs=0;
    while(cin>>tag>>ncore>>shared>>b) {
        assert(tag>=0 && tag<=6 && b>=2 && b<=3);
        assert(ncore>=5 && ncore<=6 && shared>=4 && shared<=5);
        int triples[6][3];
        for(int i=0;i<ncore;i++) for(int& z:triples[i]) cin>>z;
        Mask excluded;
        int num;
        cin>>excluded>>num;
        assert(num>=0 && num<=10);
        vector<pair<int,int>> inside(num);
        for(auto& [i,j]:inside) cin>>i>>j;
        assert(cin);
        Search test(tag,ncore,shared,b);
        test.run(triples,excluded,inside);
        inputs++;
#ifdef KS_ACTIVE_PROGRESS
        cerr<<tag<<" "<<b<<" "<<inputs<<" "<<test.total.nodes<<" "<<test.total.checks<<endl;
#endif
    }
    assert(cin.eof() && (inputs==2971 || inputs==189 || inputs==124 || inputs==65));
    for(int t=0;t<7;t++) for(int b:{2,3}) {
        auto [cases,graphs,nodes,checks]=totals[t][b];
        if(cases) cout<<t<<" "<<b<<" "<<cases<<" "<<graphs<<" "<<nodes<<" "<<checks<<endl;
    }
}
