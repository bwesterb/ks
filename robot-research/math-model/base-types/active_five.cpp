// 056ba. Search obstructions to prescribing X on five connected and four loose bases.
// Input is produced by isolated_star.py.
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

constexpr int triples[3][5][3] = {
    {{0,1,5},{1,2,6},{2,3,7},{3,4,8},{4,0,9}},
    {{0,4,5},{0,1,6},{1,2,7},{2,3,8},{3,9,10}},
    {{0,1,2},{0,3,4},{1,5,6},{2,7,8},{3,9,10}}
};

struct Profile {
    int H, delta, degree[5];
};

struct Counts {
    long long cases=0, graphs=0, nodes=0, checks=0;
};
Counts totals[3][4];
cosine::Test tester;

struct Search {
    // At order 29 the first ten vertices form the core. At order 30 there
    // are eleven. The four loose bases follow. The final vertex is X.
    int type, b, pairs, shared, offset, pole;
    int intercept, max_edges=0, max_heavy=0;
    int edges=0, heavy=0;
    Mask core, ordinary, loose, active, required, paired=0, bases[5];
    Mask g[24]{}, extra[24]{}, ban[12]{};
    int degree[24]{}, cap[24]{}, k[24]{}, limit[24]{}, used[4];
    vector<Profile> rows;
    vector<Mask> left, right;
    vector<vector<Mask>> relax_left, relax_right;
    Counts& total;

    Search(int type, int b) : type(type), b(b), total(totals[type][b]) {
        shared=type ? 4 : 5;
        offset=type ? 11 : 10;
        pole=offset+12;
        core=bit(offset)-1;
        ordinary=bit(shared)-1;
        loose=bit(pole)-1-core;
        intercept=(type ? 16 : 14)-2*b;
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
        degree[i]++;
        degree[j]++;
        k[i]+=1+(j<shared);
        k[j]+=1+(i<shared);
        edges++;
        heavy+=(i>=shared && degree[i]>2)+(j>=shared && degree[j]>2);
    }

    void undo(int i,int j) {
        heavy-=(i>=shared && degree[i]>2)+(j>=shared && degree[j]>2);
        edges--;
        k[i]-=1+(j<shared);
        k[j]-=1+(i<shared);
        degree[i]--;
        degree[j]--;
        extra[i]^=bit(j);
        extra[j]^=bit(i);
        g[i]^=bit(j);
        g[j]^=bit(i);
    }

    bool legal(int i,int j) const {
        if(heavy>max_heavy) return false;
        for(int x:{i,j}) {
            if(k[x]>limit[x] || degree[x]>cap[x]) return false;
            for(Mask a=extra[x];a;a&=a-1)
                if(k[first(a)]+k[x]>8) return false;
        }
        return true;
    }

    // Only the four loose bases are involved here.
    void choices(int i=0,Mask sel=0) {
        if(i==4) {
            right.push_back(sel);
            return;
        }
        for(int a=offset+3*i;a<offset+3*i+3;a++)
            if((active&bit(a)) && !(g[a]&sel)) choices(i+1,sel|bit(a));
    }

    bool canonical() const {
        int perm[4]={0,1,2,3};
        bool initial=true;
        array<int,12> record{};
        do {
            if(*min_element(perm+pairs,perm+4)<pairs) continue;
            array<int,12> image;
            for(int i=0;i<4;i++) {
                for(int j=0;j<3;j++) {
                    int z=offset+3*perm[i]+j, q=0;
                    for(int l=0;l<4;l++)
                        if(extra[z]&(7u<<(offset+3*perm[l]))) q|=bit(l);
                    image[3*i+j]=q;
                }
                sort(image.begin()+3*i,image.begin()+3*i+3);
            }
            if(initial) {
                record=image;
                initial=false;
            } else if(image<record) return false;
        } while(next_permutation(perm,perm+4));
        return true;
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

    bool fits(int needed,int saturated) const {
        for(auto& row:rows) {
            if(row.H<heavy || intercept+row.delta<needed) continue;
            if(saturated>pole-12-4*b+row.delta+row.H-heavy) continue;
            bool ok=true;
            for(int i=0;i<shared;i++) if(degree[i]>row.degree[i]) ok=false;
            if(ok) return true;
        }
        return false;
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
        int saturated=0;
        for(Mask t=active;t;t&=t-1) {
            int i=first(t);
            if(!degree[i]) need|=bit(i);
            if(!(paired&bit(i)) && i>=shared && degree[i]>=2) saturated++;
            if(degree[i]>=cap[i] || k[i]>=limit[i]) continue;
            if(i>=shared && degree[i]>=2 && heavy>=max_heavy) continue;
            bool can=true;
            for(Mask a=extra[i];a;a&=a-1)
                if(k[first(a)]+k[i]>=8) can=false;
            if(can) open|=bit(i);
        }
        need&=required;
        int estimate=edges+max(size_of(need&core),size_of(need&loose));
        if((need&~open) || !fits(estimate,saturated)) return;

        Mask allow[12]{}, uncovered=need&loose;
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
                if(!count || edges>=max_edges) return;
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
            if(need || !minimal()) return;
            ++total.checks;
            if(tester.refuted(pole+1,g,8)) return;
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
        if(i==4) {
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

    void run(Mask excluded,const vector<pair<int,int>>& inside) {
        for(int j=0;j<5;j++) {
            auto [a,d,i]=triples[type][j];
            triple(a,d,i);
            bases[j]=bit(a)|bit(d)|bit(i);
        }
        pairs=b-size_of(excluded);
        assert(0<=pairs && pairs<=3);
        for(int j=0;j<4;j++) {
            int i=offset+3*j;
            triple(i,i+1,i+2);
            used[j]=i+(j<pairs);
            if(j<pairs) excluded|=bit(i);
        }
        active=bit(pole)-1-excluded;
        for(Mask a=excluded;a;a&=a-1) edge(pole,first(a));
        required=active&~ordinary;
        for(Mask f:bases) if(size_of(f&ordinary)==1) required|=f&ordinary;

        for(auto& row:rows) {
            max_heavy=max(max_heavy,row.H);
            max_edges=max(max_edges,intercept+row.delta);
        }
        for(int i=0;i<pole;i++) {
            k[i]=size_of(g[i]&ordinary);
            limit[i]=5-(1+(i<shared))+!!(g[i]&excluded);
            if(g[i]&excluded) paired|=bit(i);
            for(auto& row:rows) cap[i]=max(cap[i],i<shared ? row.degree[i] : 2+row.H);
        }
        for(auto [i,j]:inside) {
            add(i,j);
            if(!legal(i,j)) return;
        }
        relax_left.resize(inside.size());
        for(Mask s=0;s<=core;s++) if(!(s&excluded)) {
            bool exact=true;
            for(Mask r:bases) if(size_of(s&r)!=1) exact=false;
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
        fill_loose();
    }
};

int main() {
#ifdef NDEBUG
    return 2;
#endif
    int type,b,num,inputs=0;
    Mask excluded;
    while(cin>>type>>b>>excluded>>num) {
        assert(type>=0 && type<=2 && b>=2 && b<=3 && num>=0 && num<=3);
        Search test(type,b);
        vector<pair<int,int>> inside(num);
        for(auto& [i,j]:inside) cin>>i>>j;
        int count;
        cin>>count;
        assert(count>0);
        test.rows.resize(count);
        for(auto& row:test.rows) {
            cin>>row.H>>row.delta;
            for(int i=0;i<test.shared;i++) cin>>row.degree[i];
        }
        assert(cin);
        test.run(excluded,inside);
        inputs++;
    }
    assert(cin.eof() && inputs==195);
    for(int t=0;t<3;t++) for(int b:{2,3}) {
        auto [cases,graphs,nodes,checks]=totals[t][b];
        cout<<t<<" "<<b<<" "<<cases<<" "<<graphs<<" "<<nodes<<" "<<checks<<endl;
    }
}
