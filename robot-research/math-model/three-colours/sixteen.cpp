// 073d. Input from geng -cqfd3. Graphs on 7 to 16 vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;

using Mask = uint32_t;
using Graph = array<Mask,25>;
int first(Mask x) { return countr_zero(x); }
Mask bit(int i) { return Mask(1)<<i; }
#include "large-stars/real_path_signs.hpp"

struct Candidate {
    int n;
    Graph adj{};
    int weight[16];

    explicit Candidate(const string& code): n(code[0]-63) {
        assert(n>=7 && n<=16);
        int k=0;
        for(int i=1;i<n;i++) for(int j=0;j<i;j++,k++) {
            if(((code[1+k/6]-63)>>(5-k%6))&1) {
                adj[i]|=bit(j);
                adj[j]|=bit(i);
            }
        }
        assert(1+(k+5)/6==int(code.size()));
        fill(weight,weight+n,1);
    }

    bool reaches(Mask subset,int target) const {
        while(subset) {
            int i=first(subset);
            subset&=subset-1;
            if(weight[i]>=target ||
               reaches(subset&~adj[i],target-weight[i])) return true;
        }
        return false;
    }

    // Add copies in nondecreasing order. Stop at a witness on this graph.
    bool possible(int i,int left,int target) {
        if(!left) {
            for(int j=0;j<n;j++) {
                int d=0;
                for(Mask a=adj[j];a;a&=a-1) d+=weight[first(a)];
                if(d<=2*weight[j]) return false;
            }
            return !reaches(bit(n)-1,target);
        }
        for(;i<n;i++) {
            ++weight[i];
            if(possible(i,left-1,target)) return true;
            --weight[i];
        }
        return false;
    }
};

int main() {
    map<int,array<long long,5>> counts;
    cosine::Test test;
    for(string code;cin>>code;) {
        Candidate g(code);
        auto &a=counts[g.n];
        ++a[0];
        if(g.reaches(bit(g.n)-1,6)) continue;
        ++a[1];
        bool ok=false;
        for(int m=g.n;m<=16;m++) if(m%3==1 && g.possible(0,m-g.n,(m+2)/3)) {
            ok=true;
            break;
        }
        if(!ok) continue;
        ++a[2];
        if(!Linear().reduce(g.adj,g.n)) continue;
        ++a[3];
        if(test.refuted(g.n,g.adj.data(),12)) continue;
        ++a[4];
        cout<<code<<" ";
        for(int i=0;i<g.n;i++) cout<<g.weight[i];
        cout<<endl;
    }
    for(auto [n,a]:counts) {
        cerr<<n;
        for(auto j:a) cerr<<" "<<j;
        cerr<<endl;
    }
}
