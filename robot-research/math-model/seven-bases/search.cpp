// 027. Read context masks from patterns.py. For each family, search for
// extra orthogonal pairs blocking all independent transversals.
// External dependency: the CaDiCaL C++ library.
#include "../squared_intervals.hpp"
#include <cadical.hpp>
#include <iostream>
#include <numeric>
#include <set>
#include <string>

#ifdef NDEBUG
#error Enable assertions
#endif

using namespace std;
using cosine::Mask;
using cosine::bit;
using Graph = array<Mask,cosine::Max>;
int pop(Mask m) { return __builtin_popcount(m); }
int first(Mask m) { assert(m); return __builtin_ctz(m); }
vector<int> members(Mask m) {
    vector<int> out;
    for (;m;m&=m-1) out.push_back(first(m));
    return out;
}
void join(Graph& g,int i,int j) {
    g[i]|=bit(j); g[j]|=bit(i);
}

struct Search {
    CaDiCaL::Solver solver;
    cosine::Test geometry;
    int n, t, m, state, aux;
    vector<Mask> sets;
    Graph active{}, augmented{};
    int id[cosine::Max][cosine::Max]{};
    vector<pair<int,int>> edges{{-1,-1}};
    vector<vector<int>> rows, where;
    long long models=0, shallow=0, deep=0;

    explicit Search(vector<Mask> contexts):sets(contexts) {
        solver.set("quiet",1);
        m=sets.size();
        t=0;
        Mask all=0;
        for (auto s:sets) {
            assert(pop(s)==2 || pop(s)==3);
            all |= s;
            if (pop(s)==2) ++t;
            for (auto x:members(s)) active[x] |= s^bit(x);
        }
        n=pop(all);
        assert(n>=16 && n<=19 && all==bit(n)-1 && t>=2 && t<=5);
        augmented=active;
        state=n+t;
        for (int i=0;i<t;++i) {
            assert(pop(sets[i])==2);
            for (int x:members(sets[i])) join(augmented,n+i,x);
            join(augmented,n+i,state);
        }

        // Optional edges have endpoints at distance at least four
        // in the union of the mandatory contexts.
        for(int i=0;i<n;++i) {
            Mask near=bit(i);
            for(int d=0;d<3;++d) {
                Mask old=near;
                for(;old;old&=old-1) near |= active[first(old)];
            }
            for(int j=i+1;j<n;++j) if (!(near&bit(j))) {
                id[i][j]=id[j][i]=edges.size();
                edges.emplace_back(i,j);
            }
        }
        aux=edges.size()-1;
        where.resize(edges.size());
    }

    void transversals(Mask chosen=0,Mask blocked=0) {
        for(auto s:sets) if (!(s&chosen)) {
            for(Mask u=s&~blocked;u;u&=u-1) {
                int i=first(u);
                transversals(chosen|bit(i),blocked|active[i]);
            }
            return;
        }
        vector<int> row;
        for(Mask x=chosen;x;x&=x-1)
            for(Mask y=x&(x-1);y;y&=y-1) {
                int e=id[first(x)][first(y)];
                if(e) row.push_back(e);
            }
        solver.clause(row);
        for(int e:row) where[e].push_back(rows.size());
        rows.push_back(row);
    }

    void constraints() {
        for(int i=0;i<n;++i) {
            int degree=0;
            for (auto s:sets) degree+=bool(s&bit(i));
            if (degree==1) {
                vector<int> row;
                for(int j=0;j<n;++j) if(id[i][j]) row.push_back(id[i][j]);
                solver.clause(row);
            }
            // An outside active ray cannot be perpendicular to two members
            // of a context. Triangles consisting of extra edges are allowed.
            for(auto s:sets) if(!(s&bit(i))) {
                auto p=members(s);
                for(int x:p) for(int y:p) if(x<y && id[i][x] && id[i][y])
                    solver.clause(-id[i][x],-id[i][y]);
            }
        }
        // Squares with a smallest vertex i and with j<l.
        auto entry=[&](int i,int j) {
            return active[i]&bit(j) ? -1 : id[i][j];
        };
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) if(entry(i,j))
          for(int k=i+1;k<n;++k) if(k!=j && entry(j,k))
            for(int l=j+1;l<n;++l) if(k!=l && entry(k,l) && entry(l,i)) {
                vector<int> c;
                for(int e:{entry(i,j),entry(j,k),entry(k,l),entry(l,i)})
                    if(e>0) c.push_back(-e);
                assert(!c.empty());
                solver.clause(c);
            }
    }

    // Only permutations preserving the context family can impose a lex cut.
    void lex(const vector<int>& p) {
        auto pp=p;
        sort(pp.begin(),pp.end());
        for(int i=0;i<n;++i) if(pp[i]!=i) return;
        for(auto s:sets) {
            Mask z=0;
            for(int i:members(s)) z|=bit(p[i]);
            if(find(sets.begin(),sets.end(),z)==sets.end()) return;
        }
        int prev=0;
        for(int e=1;e<int(edges.size());++e) {
            auto [i,j]=edges[e];
            int b=id[p[i]][p[j]];
            assert(b);
            if(b==e) continue;
            // If all earlier entries agree, require e <= b. A variable
            // for prefix equality only needs the forward implication.
            int next=++aux;
            if(prev) {
                solver.clause(-prev,-e,b);
                solver.clause(-prev,-e,next);
                solver.clause(-prev,b,next);
            } else {
                solver.clause(-e,b);
                solver.clause(-e,next);
                solver.clause(b,next);
            }
            prev=next;
        }
    }

    void symmetries() {
        vector<int> p(n);
        iota(p.begin(),p.end(),0);
        for(int i=0;i<n;++i) for(int j=0;j<i;++j) {
            swap(p[i],p[j]); lex(p); swap(p[i],p[j]);
        }
        for(Mask a:sets) for(Mask b:sets) if(a<b && pop(a)==pop(b) && !(a&b)) {
            auto x=members(a), y=members(b);
            do {
                for(int i=0;i<int(x.size());++i) swap(p[x[i]],p[y[i]]);
                lex(p);
                for(int i=0;i<int(x.size());++i) swap(p[x[i]],p[y[i]]);
            } while(next_permutation(y.begin(),y.end()));
        }
    }

    void run() {
        transversals();
        constraints();
        symmetries();
        while (true) {
            int result=solver.solve();
            if(result==20) return;
            assert(result==10);
            ++models;
            vector<int> selected, count(rows.size(),0);
            for (int e=1;e<int(edges.size());++e) if(solver.val(e)>0) {
                selected.push_back(e);
                for(int r:where[e]) ++count[r];
            }
            for(int z:count) assert(z>0);
            // Remove dispensable edges. Only an actual geometric exclusion
            // authorizes blocking this subgraph and all of its supersets.
            Graph g=augmented;
            vector<int> block;
            for(auto it=selected.rbegin();it!=selected.rend();++it) {
                int e=*it;
                bool keep=false;
                for(int r:where[e]) if(count[r]==1) { keep=true; break; }
                if(keep) {
                    auto [i,j]=edges[e];
                    join(g,i,j);
                    block.push_back(-e);
                } else for(int r:where[e]) --count[r];
            }
            if (geometry.refuted(state+1,g.data(),1)) ++shallow;
            else if (geometry.refuted(state+1,g.data(),64)) ++deep;
            else {
                cerr<<"Unresolved "<<state+1;
                for(int i=0;i<=state;++i) cerr<<" "<<g[i];
                cerr<<endl;
                exit(2);
            }
            solver.clause(block);
        }
    }
};

int main() {
    cerr<<CaDiCaL::Solver::signature()<<endl;
    int m, index=0;
    while(cin>>m) {
        assert(m==6 || m==7);
        vector<Mask> sets(m);
        for(auto& x:sets) if(!(cin>>x)) return 2;
        Search s(sets);
        s.run();
        cout<<++index<<" "<<m<<" "<<s.t<<" "<<s.n<<" "<<s.rows.size()
            <<" "<<s.models<<" "<<s.shallow<<" "<<s.deep<<endl;
    }
    if(!cin.eof()) return 2;
}
