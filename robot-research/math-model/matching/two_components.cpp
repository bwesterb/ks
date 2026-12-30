// 041f, two nonsingleton components and two or three singletons.
#include <cstdlib>
#include <iostream>
#include <string>
#include "../squared_intervals.hpp"

using namespace std;
using cosine::bit;
using cosine::Mask;
using Edge = pair<int,int>;
using Options = array<Edge,10>;

Mask g[31], banned[31], eligible;
int n;
vector<Mask> lists, selections;
long long nodes, checks;
cosine::Test test;

void edge(int a,int b) { g[a]|=bit(b); g[b]|=bit(a); }
void drop(int a,int b) { g[a]^=bit(b); g[b]^=bit(a); }
void triple(int a,int b,int c) { edge(a,b); edge(a,c); edge(b,c); }

void enumerate(size_t i,Mask chosen) {
    if (i==lists.size()) {
        selections.push_back(chosen);
        return;
    }
    for (Mask t=lists[i];t;t&=t-1)
        enumerate(i+1,chosen|bit(__builtin_ctz(t)));
}

void solve() {
    ++nodes;
    // Candidates are nonedges a,b with a<b. Any walk of length three
    // between such endpoints is a simple path and forbids the edge.
    Mask allowed[31]{};
    for (Mask t=eligible;t;t&=t-1) {
        int a=__builtin_ctz(t);
        Mask possible=eligible & ~(bit(a+1)-1) & ~(g[a]|banned[a]);
        for (Mask s=g[a];s;s&=s-1)
            for (Mask v=g[__builtin_ctz(s)];v;v&=v-1)
                possible&=~g[__builtin_ctz(v)];
        allowed[a]=possible;
    }
    // Pick an independent selection with fewest possible new edges.
    int best=11;
    Options candidates;
    for (Mask chosen:selections) {
        int count=0;
        for (Mask u=chosen;u;u&=u-1) {
            int a=__builtin_ctz(u);
            if (g[a]&u) { count=11; break; }
            count+=__builtin_popcount(allowed[a]&u);
            if (count>=best) break;
        }
        if (count==0) return;
        if (count>=best) continue;
        best=count;
        int i=0;
        for (Mask u=chosen;u;u&=u-1) {
            int a=__builtin_ctz(u);
            for (Mask v=allowed[a]&u;v;v&=v-1) candidates[i++]={a,__builtin_ctz(v)};
        }
        assert(i==count);
    }
    if (best==11) {
        ++checks;
        if (test.refuted(n,g,1)) return;
        cerr<<"Unresolved two-component case\n";
        exit(1);
    }
    for (int i=0;i<best;++i) {
        auto [a,b]=candidates[i];
        edge(a,b);
        solve();
        drop(a,b);
        banned[a]|=bit(b);
    }
    for (int i=0;i<best;++i) {
        auto [a,b]=candidates[i];
        banned[a]^=bit(b);
    }
}

void cycle(int start,int length) {
    for (int j=0;j<length;++j)
        triple(start+j,start+length+j,start+length+(j+1)%length);
}

void run(int second,Mask first_options,Mask second_options,
         const string& sizes,int private_hit=0) {
    n=0;
    nodes=checks=0;
    fill(g,g+31,0);
    fill(banned,banned+31,0);
    cycle(0,5);
    if (second==0) {
        // Paths of lengths 2,3,3. Boundary labels 10 through 14.
        triple(15,16,17);
        triple(18,19,20);
        triple(15,21,10);
        triple(18,21,11);
        triple(16,19,12);
        triple(17,22,13);
        triple(20,22,14);
        n=23;
    } else {
        cycle(10,second);
        n=10+2*second;
    }
    lists={first_options,second_options<<10};
    for (char c:sizes) {
        triple(n,n+1,n+2);
        lists.push_back((bit(c-'0')-1)<<n);
        n+=3;
    }
    assert(n<=30 && lists.size()<=5);
    // In the endpoint cases h is between 0 and 1, q=22 and p=21 or 23.
    if (private_hit) edge(6,private_hit);
    eligible=0;
    for (Mask options:lists) eligible|=options;
    selections.clear();
    enumerate(0,0);
    solve();
    cout<<second<<' '<<first_options<<' '<<second_options<<' '
        <<sizes<<' '<<private_hit<<' '<<nodes<<' '<<checks<<endl;
}

int main() {
    cout<<"second first_mask second_mask sizes private_hit nodes interval_tests\n";
    for (int second:{5,7,0}) for (string lengths:{"22","13"})
        run(second,31,second==7?127:31,lengths);
    run(5,7,31,"333");
    run(5,11,31,"333");
    run(5,15,15,"333");
    run(5,15,31,"233");
    run(5,3,31,"233",21);
    run(5,3,31,"233",23);
}
