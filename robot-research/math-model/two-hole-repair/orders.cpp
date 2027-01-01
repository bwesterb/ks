// 107. Compile with the Graph and Parity definitions of 057zzaj.
// The replay script makes path.hpp from the prefix of sign_rank.cpp.
#include "path.hpp"
#include <utility>

// Work directly with ordinary graph6 on at most 31 vertices.
// The input order is also used to choose representatives of colour orbits.
struct Problem {
    int n, m = 0, t = 0, degree[32]{}, mult[32]{};
    Mask all, nbr[32]{}, tri[32]{}, at[32]{}, group[3]{};
    explicit Problem(const string& s): n(s[0]-63), all(bit(n)-1) {
        assert(4 <= n && n <= 31 && int(s.size()) == 1+(n*(n-1)+11)/12);
        int p = 0;
        for (int i=0; i<n; i++) for (int j=0; j<i; j++,p++) {
            if (((s[1+p/6]-63)>>(5-p%6))&1) {
                nbr[i] |= bit(j);
                nbr[j] |= bit(i);
                m++;
            }
        }
        for (int i=0; i<n; i++) {
            degree[i] = popcount(nbr[i]);
            for (int j=0; j<i; j++) {
                Mask v = nbr[i]&nbr[j];
                assert(popcount(v)<=1);
                if (!(nbr[i]&bit(j)) || !(v&(bit(j)-1))) continue;
                assert(t<32);
                tri[t] = bit(i)|bit(j)|v;
                for (Mask u=tri[t]; u; u&=u-1) {
                    mult[first(u)]++;
                    at[first(u)] |= bit(t);
                }
                t++;
            }
        }
    }

    bool selection(Mask need, Mask possible) const {
        if (!need) return true;
        Mask options = all;
        for (Mask w=need; w; w&=w-1) {
            Mask v = tri[first(w)]&possible;
            if (!v) return false;
            if (popcount(v)<popcount(options)) options = v;
        }
        for (Mask v=options; v; v&=v-1) {
            int x = first(v);
            if (selection(need&~at[x], possible&~nbr[x])) return true;
        }
        return false;
    }

    template<class Callback>
    bool labels(Mask todo, int used, Callback& visit) {
        if (!todo) return visit();
        int a=-1, best=-1, banned=0;
        for (Mask v=todo; v; v&=v-1) {
            int x=first(v);
            unsigned block=0;
            for (int j=0; j<used; j++) if (nbr[x]&group[j]) block |= 1<<j;
            if (block==7) return false;
            int score=200*popcount(block)+4*degree[x]+popcount(nbr[x]&todo);
            if (score>best) a=x, best=score, banned=block;
        }
        for (int j=0; j<min(used+1,3); j++) if (!(banned&(1<<j))) {
            group[j] |= bit(a);
            bool done = labels(todo^bit(a), max(used,j+1), visit);
            group[j] ^= bit(a);
            if (done) return true;
        }
        return false;
    }

    template<class Callback>
    bool holes(bool single, Callback& visit) {
        for (int i=0; i<n; i++) {
            if (single) {
                if (labels(all^bit(i),0,visit)) return true;
            } else {
                for (int j=0; j<i; j++) {
                    if (mult[i]+mult[j]<3) continue;
                    if (labels(all^bit(i)^bit(j),0,visit)) return true;
                }
            }
        }
        return false;
    }
};

// Equations in the signs of the representatives at the vertices.
struct Flips {
    Mask line[32]{};
    int rhs[32]{};
    bool add(Mask row,int value) {
        while (row) {
            int i=first(row);
            if (!line[i]) {
                line[i]=row;
                rhs[i]=value;
                return true;
            }
            value ^= rhs[i];
            row ^= line[i];
        }
        return value==0;
    }
    template<class Callback>
    bool solutions(int i,Mask signs,Callback& visit) const {
        if (i<0) return visit(signs);
        if (!line[i]) return solutions(i-1,signs,visit)
                         || solutions(i-1,signs|bit(i),visit);
        int b = (popcount(line[i]&signs)&1)^rhs[i];
        return solutions(i-1,signs|(b?bit(i):0),visit);
    }
};

struct Lift {
    const Problem& g;
    int W[32][32]{}, D[32][32]{};
    Mask signs=0;
    Lift(const Problem& g,const Graph& graph,int u):g(g) {
        auto vec=graph.sys.solution(u);
        auto val=[&](int i){return (vec[i/64]>>(i%64))&1;};
        for (int i=0; i<g.n; i++) for (int j=0; j<g.n; j++) {
            W[i][j]=val(graph.wedge[i][j])^(i>j);
            auto [a,b,f]=graph.ref[i][j];
            D[i][j]=a ? (val(a)^val(b)^f ? -1 : 1) : 0;
        }
    }

    int dot(int i,int j) const {
        return D[i][j]*((((signs>>i)^(signs>>j))&1) ? -1 : 1);
    }

    // Is the difference in coordinate a allowed to dominate?
    // 0 excludes it, +/-1 fixes its sign, 2 allows both signs.
    int compare(int i,int j,int a) const {
        Mask u=g.nbr[i]&g.group[a], v=g.nbr[j]&g.group[a];
        if (u&v) return 0;
        int s=0;
        for (; u; u&=u-1) {
            int h=dot(j,first(u));
            if (h && h==-s) return 0;
            if (h) s=h;
        }
        for (; v; v&=v-1) {
            int h=-dot(i,first(v));
            if (h && h==-s) return 0;
            if (h) s=h;
        }
        return s?s:2;
    }

    int orders() const {
        int result=3;
        for (int a=0; a<3; a++) {
            Mask group=g.group[a], plus[32]{}, minus[32]{};
            for (Mask u=group; u; u&=u-1) for (Mask v=u&(u-1); v; v&=v-1) {
                int i=first(u), j=first(v);
                int p=compare(i,j,(a+1)%3), q=compare(i,j,(a+2)%3);
                if (!p && !q) return 1;
                auto add=[&](Mask* out,int s) {
                    if (s==1) out[i] |= bit(j);
                    if (s==-1) out[j] |= bit(i);
                };
                if (!q || !p || p==q) add(plus,p?p:q);
                if (!q || !p || p==-q) add(minus,p?p:-q);
            }
            for (Mask* out:{plus,minus}) {
                Mask u=group;
                while (u) {
                    Mask sinks=0;
                    for (Mask v=u; v; v&=v-1)
                        if (!(out[first(v)]&u)) sinks |= bit(first(v));
                    if (!sinks) { result=2; break; }
                    u ^= sinks;
                }
            }
        }
        return result;
    }

    // 0 impossible wedge signs, 1 or 2 impossible coordinate orders, 3 open.
    int test() {
        Flips f;
        for (int a=0; a<2; a++) if (g.group[a]) f.add(bit(first(g.group[a])),0);
        for (int x=0; x<g.n; x++) {
            if (!((g.group[0]|g.group[1]|g.group[2])&bit(x))) f.add(bit(x),0);
            for (int a=0; a<3; a++) {
                Mask v=g.nbr[x]&g.group[(a+1)%3], w=g.nbr[x]&g.group[(a+2)%3];
                Mask firstrow=0;
                int firstbit=0;
                for (Mask y=v; y; y&=y-1) for (Mask z=w; z; z&=z-1) {
                    Mask row=bit(first(y))|bit(x)|bit(first(z));
                    int rhs=W[first(y)][first(z)]^1;
                    if (g.group[a]&bit(x)) {
                        if (!f.add(row,rhs)) return 0;
                    } else if (!firstrow) firstrow=row, firstbit=rhs;
                    else if (!f.add(row^firstrow,rhs^firstbit)) return 0;
                }
            }
        }
        int state=1;
        auto check=[&](Mask val) {
            signs=val;
            state=max(state,orders());
            return state==3;
        };
        f.solutions(g.n-1,0,check);
        return state;
    }
};

int main() {
    // All flat uncolourables, minimum degree three, covered by 062e,
    // with an abstract proper labelling, with path signs, with both,
    // with the wedge signs, with local comparisons, with acyclic orders.
    map<int,array<long long,10>> totals;
    string s;
    while (cin>>s) {
        Problem g(s);
        bool single=(g.n==31);
        if (!single && (*min_element(g.mult,g.mult+g.n)<1
                  || *max_element(g.mult,g.mult+g.n)>2)) continue;
        if (g.selection(bit(g.t)-1,g.all)) continue;
        auto& c=totals[g.n];
        c[0]++;
        if (*min_element(g.degree,g.degree+g.n)<3) continue;
        c[1]++;
        if (!single && g.n==30 && g.m>68) continue;
        c[2]++;
        auto accept=[](){return true;};
        bool labels=g.holes(single,accept);
        c[3]+=labels;
        Graph graph(s);
        if (!graph.paths(false)) continue;
        c[4]++;
        if (!labels) continue;
        c[5]++;
        assert(graph.h<=10);
        int state=0, count=0;
        bool old=graph.edge_tests();
        for (int u=0; u<(1<<graph.h); u++) {
            Lift lift(g,graph,u);
            auto check=[&](){
                int r=lift.test();
                state=max(state,r);
                count+=r==3;
                return !single && state==3;
            };
            if (g.holes(single,check)) break;
        }
        c[6]+=state>=1;
        c[7]+=state>=2;
        c[8]+=state==3;
        c[9]+=old;
        if (state==3 && !single) {
            assert(old);  // Inclusion observed on these controls only.
            cout<<s<<"\n";
        }
        if (single) {
            assert(graph.h==0 && g.m==71 && count==16);
            cerr<<"CK31 checked "<<count<<" labellings\n";
        }
    }
    for (auto [n,c]:totals) {
        cerr<<n;
        for (auto t:c) cerr<<" "<<t;
        cerr<<"\n";
    }
}
