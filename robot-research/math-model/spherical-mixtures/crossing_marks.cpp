// 084d. Read the --list output of low_degree_mates.cpp through order 16.
// Emit the cases for the --glued mode of three_separation.cpp.
#include "../squared_intervals.hpp"
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using M=uint32_t;
constexpr M b(int j) { return 1u<<j; }
#define EACH(i,m) for(M p_##i=(m), i; p_##i && (i=countr_zero(p_##i),true); p_##i&=p_##i-1)
long long tested[4][17]{}, passed[4][17]{};

struct Family {
    int n=0;
    M g[18]{}, low=0;
    vector<M> bases, edges, choices;

    void visit(M yes,M no) {
        for(M h:bases) if(!(h&yes)) {
            EACH(i,h&~no) visit(yes|b(i),no|g[i]);
            return;
        }
        choices.push_back(yes);
    }
    void check(int kind,M a=0,M d=0) {
        tested[kind][n]++;
        int l=n;
        M p[18]{};
        copy_n(g,n,p);
        for(M f:{a,d}) if(f) {
            p[l]=f;
            EACH(i,f) p[i]|=b(l);
            ++l;
        }
        for(int i=1;i<l;i++) for(int j=0;j<i;j++)
            if(popcount(p[i]&p[j])>1) return;
        cosine::Test z;
        if(z.refuted(l,p,5)) return;
        passed[kind][n]++;
        for(int i=0;i<l;i++) cout<<p[i]<<(i+1==l?'\n':' ');
    }

    // Is the missing third bit of a forced to imply some old bit c?
    // If so, try the two pairs hitting every selection that meets a.
    void one(M a) {
        M forced=(b(n)-1)&~a;
        vector<M> zero;
        for(M s:choices) {
            if(s&a) zero.push_back(s);
            else forced&=s;
            if(!forced) return;
        }
        if(zero.empty()) return; // a member of a can be selected
        vector<M> pairs;
        for(int i=1;i<n;i++) for(int j=0;j<i;j++) {
            M h=b(i)|b(j);
            if(all_of(zero.begin(),zero.end(),[&](M s){return bool(s&h);}))
                pairs.push_back(h);
        }
        for(M u:pairs) for(M v:pairs) if(u<=v && !(a&u&v))
            EACH(c,forced&~(u|v)) {
                if(low&~(a|u|v|b(c))) continue;
                // The old c and the added ray cannot be equal in
                // all colourings by 054e, since the latter has degree 2.
                if(all_of(zero.begin(),zero.end(),[&](M s){return !(s&b(c));}))
                    continue;
                check(1,a);
            }
    }

    // Equal third bits for two disjoint edges outside the bases.
    void two(M a,M d) {
        if(all_of(choices.begin(),choices.end(),[&](M s){return bool(s&a)==bool(s&d);}))
            check(2,a,d);
    }

    // Three marks, no edges among them and no low degrees elsewhere.
    void three() {
        for(int i=2;i<n;i++) EACH(j,(b(i)-1)&~g[i]) EACH(k,(b(j)-1)&~(g[j]|g[i])) {
            M h=b(i)|b(j)|b(k);
            if(low&~h) continue;
            M type=0;
            for(M s:choices) {
                M code=((s>>i&1)<<2)|((s>>j&1)<<1)|(s>>k&1);
                type|=b(code);
            }
            if(!(type&22) || (!(type&1) && popcount(type&104)<3))
                check(3);
        }
    }

    void run(const string& line) {
        istringstream str(line);
        M m;
        while(str>>m) { assert(n<16); g[n++]=m; }
        for(int i=0;i<n;++i) {
            if(popcount(g[i])==2) low|=b(i);
            EACH(j,g[i]&(b(i)-1)) {
                M t=g[i]&g[j];
                if(!t) edges.push_back(b(i)|b(j));
                if(t&(b(j)-1)) bases.push_back(b(i)|b(j)|t);
            }
        }
        visit(0,0);
        if(choices.empty()) return; // 073
        for(M a:edges) {
            one(a);
            for(M d:edges) if(a<d && !(a&d)) two(a,d);
        }
        if(n<=15) three();
    }
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    int count=0;
    while(getline(cin,line)) { Family f; f.run(line); ++count; }
    assert(count==551519);
    for(int k=1;k<=3;k++) for(int i=3;i<=16;i++) if(tested[k][i])
        cerr<<k<<" "<<i<<" "<<tested[k][i]<<" "<<passed[k][i]<<"\n";
}
