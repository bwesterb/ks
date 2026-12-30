// 041d. Run via run_five_loose.py. No graph input.
#include <cstdlib>
#include <iostream>
#include <set>
#include "bisector.hpp"

using namespace std;
using cosine::bit;
using cosine::Mask;
using Edge = pair<int,int>;
using Options = vector<Edge>;
constexpr int first(int i) { return 2+3*i; }
constexpr Mask terminals = bit(0) | bit(1);
int k;  // loose bases
long long nodes, failures, survivors, second_nodes;
cosine::Test test;

struct Graph {
    array<Mask,30> g{}, banned{};

    void edge(int a,int b) { g[a]|=bit(b); g[b]|=bit(a); }
    void drop(int a,int b) { g[a]^=bit(b); g[b]^=bit(a); }
    void triple(int a,int b,int c) { edge(a,b); edge(a,c); edge(b,c); }

    // Add one independent choice in each loose base except skip.
    Mask choose(Mask selected,int i=0,int skip=-1) const {
        if (i==k) return selected;
        if (i==skip) return choose(selected,i+1,skip);
        for (int x=first(i); x<first(i+1); ++x) if (!(g[x]&selected)) {
            Mask answer=choose(selected|bit(x),i+1,skip);
            if (answer) return answer;
        }
        return 0;
    }

    bool square(int a,int b) const {
        for (Mask t=g[a]; t; t&=t-1)
            if (g[__builtin_ctz(t)]&g[b]) return true;
        return false;
    }

    Options options(Mask selected) const {
        Options out;
        for (Mask u=selected; u; u&=u-1)
            for (Mask v=u&(u-1); v; v&=v-1) {
                int a=__builtin_ctz(u), b=__builtin_ctz(v);
                assert(a<b && !(g[a]&bit(b)));
                if (!(banned[a]&bit(b)) && !square(a,b)) out.emplace_back(a,b);
            }
        return out;
    }

    void branch(const Options& candidates, void (Graph::*next)()) {
        for (auto [a,b]:candidates) {
            edge(a,b);
            (this->*next)();
            drop(a,b);
            banned[a]|=bit(b);
        }
        for (auto [a,b]:candidates) banned[a]^=bit(b);
    }

    // Stage two. Three private-ray groups {P0}, {P1,R1}, {P2,R2}.
    void exposures() {
        ++second_nodes;
        constexpr int rays[5]={21,24,25,28,29};
        Options best;
        for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) {
            if ((i+1)/2==(j+1)/2) continue;
            int a=rays[i], b=rays[j];
            if (g[a]&bit(b)) continue;
            Mask choice=choose(bit(a)|bit(b));
            if (!choice) continue;
            auto current=options(choice);
            if (current.empty()) return;
            if (best.empty() || current.size()<best.size()) best=current;
        }
        if (best.empty()) {
            cerr<<"Unresolved stage two\n";
            exit(1);
        }
        branch(best,&Graph::exposures);
    }

    void attach() const {
        assert(k==5);
        Graph next;
        next.g=g;  // discard stage-one bans, keep only the required edges
        // h=0, Q1=1, Q2=17. The bisector is no longer used.
        next.triple(0,20,21);    // H0
        next.triple(18,19,20);   // S0
        next.triple(0,23,24);    // H1
        next.triple(1,22,23);    // S1
        next.triple(18,22,25);   // D1
        next.triple(0,27,28);    // H2
        next.triple(17,26,27);   // S2
        next.triple(19,26,29);   // D2
        for (int i=0;i<30;++i) for (int j=0;j<i;++j)
            if (__builtin_popcount(next.g[i]&next.g[j])>1) return;
        next.exposures();
    }

    // Stage one. Keep terminal and base labels fixed. Two loose bases
    // have at most one contact, so this key retains every endpoint.
    using Key = array<unsigned char,15>;
    static set<Key> seen;
    Key key() const {
        Key out{};
        for (int i=0;i<k;++i) {
            for (int x=first(i);x<first(i+1);++x)
                for (Mask t=g[x];t;t&=t-1) {
                    int y=__builtin_ctz(t);
                    out[x-2]|=bit(y<2 ? y : 2+(y-2)/3);
                }
            sort(out.begin()+3*i,out.begin()+3*i+3);
        }
        return out;
    }

    void obstruction() {
        ++nodes;
        if (Mask solution=choose(terminals)) {
            // Terminal incidences are already fixed.
            branch(options(solution & ~terminals),&Graph::obstruction);
            return;
        }
        for (int i=0;i<k;++i) if (!choose(terminals,0,i)) return;
        for (int i=0;i<k;++i) for (int x=first(i);x<first(i+1);++x)
            for (int y=2;y<first(i);++y) if (g[x]&bit(y)) {
                drop(x,y);
                bool ok=choose(terminals);
                edge(x,y);
                if (!ok) return;
            }
        ++failures;
        if (!seen.insert(key()).second) return;
        if (test.refuted(first(k)+1,g.data(),1)) return;
        ++survivors;
        if (k<5) {
            cerr<<"Unresolved with "<<k<<" loose bases\n";
            exit(1);
        }
        attach();
    }
};
set<Graph::Key> Graph::seen;

void types(int i,int last,bool common,Graph graph) {
    if (i==k) { graph.obstruction(); return; }
    int a=first(i);
    graph.triple(a,a+1,a+2);
    for (int t=last;t<5;++t) {
        if (t==3 && common) continue;
        Graph next=graph;
        if (t==0 || t==1 || t==3) next.edge(0,a);
        if (t==0 || t==2 || t==3) next.edge(1,a+(t==0));
        types(i+1,t,common || t==3,next);
    }
}

int main() {
    cout<<"k nodes minimal representatives survivors second_nodes\n";
    for (k=2;k<=5;++k) {
        nodes=failures=survivors=second_nodes=0;
        Graph::seen.clear();
        types(0,0,false,Graph{});
        cout<<k<<' '<<nodes<<' '<<failures<<' '<<Graph::seen.size()<<' '
            <<survivors<<' '<<second_nodes<<endl;
    }
}
