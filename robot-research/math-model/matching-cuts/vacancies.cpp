// 090d and 090g. One instance per line from vacancies.py or nine_paths.py.
// Requires CaDiCaL. Only use ordinary clauses, no assumptions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <cadical.hpp>
#include "squared_intervals.hpp"
using namespace std;

using Mask = uint32_t;
using Graph = array<Mask,25>;
int first(Mask x) { return countr_zero(x); }
Mask bit(int i) { return Mask(1)<<i; }
#include "large-stars/real_path_signs.hpp"

struct Search {
    int edge[25][25]{}, n=0, t=0, variables=0;
    Graph core{}, support{}, groups{};
    vector<pair<int,int>> pairs{{-1,-1}};
    CaDiCaL::Solver sat;
    long long rows=0;

    // An independent selection with disjoint supports that covers t-1
    // or t groups must contain a contact in a counterexample.
    void selections(int start,Mask used,Mask chosen) {
        if(popcount(used)>=t-1) {
            if(popcount(used)==t) {
                for(Mask u=chosen;u;u&=u-1)
                    if(has_single_bit(support[first(u)])) return; // subsumed
            }
            for(Mask u=chosen;u;u&=u-1) {
                for(Mask v=u&(u-1);v;v&=v-1) {
                    int e=edge[first(u)][first(v)];
                    if(e) sat.add(e);
                }
            }
            sat.add(0);
            ++rows;
            return;
        }
        for(int i=start;i<n;i++) if(!(support[i]&used))
            selections(i+1,used|support[i],chosen|bit(i));
    }

    // Keep a lexicographic minimum under this involution, false first.
    void exchange(const vector<int>& a,const vector<int>& b) {
        int p[25];
        iota(p,p+n,0);
        assert(a.size()==b.size());
        for(int i=0;i<int(a.size());i++) swap(p[a[i]],p[b[i]]);
        int prev=0;
        for(int k=1;k<int(pairs.size());k++) {
            auto [x,y]=pairs[k];
            int l=edge[p[x]][p[y]];
            assert(l);
            if(l<=k) continue;
            if(prev) sat.add(-prev);
            sat.add(-k); sat.add(l); sat.add(0);
            int e=++variables;
            for(int v:{-k,l}) {
                if(prev) sat.add(-prev);
                sat.add(v); sat.add(e); sat.add(0);
            }
            prev=e;
        }
    }

    // If v is taken it costs marks w(u) for neighbours u, except those
    // inside bases hit by v. Failure at nine requires more than five
    // marks left by 090d. Use minimal rows to require that weight.
    void require(int v, int start, int left, Mask omit) {
        bool end=true;
        for(int i=start;i<n;i++) if(edge[v][i]&&popcount(support[i])<=left) {
            require(v,i+1,left-popcount(support[i]),omit|bit(i));
            end=false;
        }
        if(!end)return;
        for(int i=0;i<start;i++) if(!(omit&bit(i))&&edge[v][i]
                   &&popcount(support[i])<=left)return;
        for(int i=0;i<n;i++)if(!(omit&bit(i))&&edge[v][i])sat.add(edge[v][i]);
        sat.add(0);
    }
    void bound() {
        for(int v=0;v<n;v++){
            if(has_single_bit(support[v]) && popcount(core[v])==2){
                for(int j=0;j<n;j++)if(edge[v][j])sat.add(edge[v][j]);
                sat.add(0);
            }
            int left=2*popcount(support[v]);
            for(Mask u=core[v];u;u&=u-1)left-=popcount(support[first(u)]);
            if(left>=0)require(v,0,left,0);
        }
    }

    void forbid(initializer_list<pair<int,int>> cycle) {
        for(auto [x,y]:cycle)if(!edge[x][y]&&!(core[x]&bit(y)))return;
        for(auto [x,y]:cycle) if(int v=edge[x][y]) sat.add(-v);
        sat.add(0);
    }

    void read(const string& sizes) {
        t=int(sizes.size());
        cin>>n;
        assert((t==8 && n>=14 && n<=19) || (t==9 && n>=13 && n<=18));
        for(int i=0;i<n;i++) {
            cin>>support[i];
            assert(cin && support[i] && support[i]<bit(t));
            for(Mask u=support[i];u;u&=u-1) groups[first(u)]|=bit(i);
            for(int j=0;j<i;j++) if(support[i]&support[j]) {
                core[i]|=bit(j);
                core[j]|=bit(i);
            }
        }
        sat.set("quiet",1);
        // In the nine-basis run, skip contacts closing a triangle or a square.
        // On eight bases use the original variable order from 090d.
        Graph close=core;
        for(int i=0;i<n;i++)
            for(Mask p=core[i];p;p&=p-1)close[i]|=core[first(p)];
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
            if(!(core[i]&bit(j))) {
                if(t==9 && (close[i]&(bit(j)|core[j])))continue;
                edge[i][j]=edge[j][i]=++variables;
                pairs.push_back({i,j});
            }
        for(int i=0;i<n;i++) for(int j=0;j<i;j++) for(int k=0;k<j;k++) {
            if(!(support[i]&support[j]&support[k]))
                forbid({{i,j},{j,k},{k,i}});
            for(int h=0;h<k;h++) {
                forbid({{i,j},{j,k},{k,h},{h,i}});
                forbid({{i,j},{j,h},{h,k},{k,i}});
                forbid({{i,h},{h,j},{j,k},{k,i}});
            }
        }
        for(int i=0;i<n;i++) for(int j=0;j<i;j++)
            if(support[i]==support[j]) exchange({i},{j});
        for(int i=0;i<t;i++) {
            assert(popcount(groups[i])==sizes[i]-'0');
            for(int j=0;j<i;j++) if(sizes[i]==sizes[j]) {
                vector<int>a,b;
                for(int x=0;x<n;x++) {
                    if(support[x]==bit(i)) a.push_back(x);
                    if(support[x]==bit(j)) b.push_back(x);
                }
                if(a.size()==b.size() && int(a.size())==sizes[i]-'0')
                    exchange(a,b);
            }
        }
        if(t==9)bound();
        selections(0,0,0);
    }

    int test(const Graph& g,int depth) const {
        if(!Linear().reduce(g,n)) return 1;
        if(depth<0) return 0;
        static cosine::Test ct;
        return ct.refuted(n,g.data(),depth)?2:0;
    }

    bool run(const string& sizes) {
        read(sizes);
        int signs=0, intervals=0;
        for(;;) {
            int z=sat.solve();
            if(z==20) {
                cout<<sizes<<" "<<n<<" "<<z<<" "<<signs
                    <<" "<<intervals<<" "<<rows<<endl;
                return true;
            }
            if(z!=10) return false;
            auto g=core;
            vector<int> selected;
            for(int j=1;j<int(pairs.size());j++) if(sat.val(j)==j) {
                auto [x,y]=pairs[j];
                g[x]|=bit(y);
                g[y]|=bit(x);
                selected.push_back(j);
            }
            int reason=test(g,6);
            if(!reason) reason=test(g,24);
            if(!reason) return false;
            if(reason==1) ++signs;
            else ++intervals;
            // Delete a contact only if the smaller positive graph
            // still fails a necessary real-geometry test.
            for(int k:selected) {
                auto [x,y]=pairs[k];
                g[x]^=bit(y);
                g[y]^=bit(x);
                if(!test(g,reason==1 ? -1 : 2)) {
                    g[x]|=bit(y);
                    g[y]|=bit(x);
                    sat.add(-k);
                }
            }
            sat.add(0);
        }
    }
};

int main() {
    string s;
    while(cin>>s) if(!Search().run(s)) {
        cerr<<"Unresolved "<<s<<endl;
        return 1;
    }
}
