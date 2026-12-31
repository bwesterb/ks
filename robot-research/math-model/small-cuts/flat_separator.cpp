// 057zzbm. Input from flat_separator.py. The path sign checker
// is from 054d. Its renamed unused entry point can give a warning.
#define main unused_separation_main
#include "three_separation.cpp"
#undef main
#include <cadical.hpp>

namespace {
int first(Mask x) { return countr_zero(x); }

struct Search {
    CaDiCaL::Solver solver;
    int variables=0;
    int edge[31][31]{};
    Mask first_side,second_side,marks,shared=0,owner[31]{};

    // Enumerate all side selections with this boundary word. Any
    // unblocked selection forces the indicator v for the word.
    bool selections(int v,Mask side,Mask m,Mask off,int i=0) {
        while (i<12 && ((m&bases[i]) || (bases[i]&~side))) ++i;
        if (i==12) {
            vector<int> p{v};
            for (Mask q=m; q; q&=q-1) for (Mask z=q&(q-1); z; z&=z-1) {
                int d=edge[first(q)][first(z)];
                if (d) p.push_back(d);
            }
            solver.clause(p);
            return true;
        }
        bool found=false;
        for (Mask q=bases[i]&~off; q; q&=q-1) {
            int x=first(q);
            found|=selections(v,side,m|bit(x),off|g[x],i+1);
        }
        return found;
    }

    void boundary() {
        vector<Mask> states;
        vector<int> a,b;
        Mask X=first_side|marks,Y=second_side|marks;
        for (Mask t=marks;; t=(t-1)&marks) {
            Mask off=marks^t;
            for (Mask q=t; q; q&=q-1) off|=g[first(q)];
            if (!(t&off)) {
                states.push_back(t);
                int x=++variables,y=++variables;
                if (!selections(x,X,t,off)) solver.clause(-x);
                if (!selections(y,Y,t,off)) solver.clause(-y);
                solver.clause(-x,-y);
                a.push_back(x);
                b.push_back(y);
            }
            if (!t) break;
        }
        // One selected ray or two zeros on at most nineteen rays.
        for (Mask side:{X,Y}) {
            const auto& v=side==X ? a : b;
            auto insist=[&](Mask ones,Mask zeros) {
                vector<int> h;
                for (int z=0; z<int(states.size()); z++) {
                    Mask t=states[z],y=t|ones,h0=(marks^t)|zeros;
                    if (y&h0) continue;
                    bool ok=true;
                    for (Mask q=ones; q; q&=q-1) if (g[first(q)]&y) ok=false;
                    for (Mask d:bases) if (!(d&~h0)) ok=false;
                    if (ok) h.push_back(v[z]);
                }
                solver.clause(h);
            };
            Mask universe=marks;
            for (Mask t:bases) if (popcount(t&marks)>=2) universe|=t;
            for (Mask p=universe; p; p&=p-1) {
                insist(bit(first(p)),0);
                for (Mask q=p&(p-1); q; q&=q-1) {
                    Mask d=bit(first(p))|bit(first(q));
                    if (popcount(side|d)<=19) insist(0,d);
                }
            }
        }
    }

    // Lexicographic order of the rows for interchangeable private
    // members of one basis. A true flag requires some earlier 1,0.
    void order(int i,int j) {
        int flag=0;
        for (int k=0; k<n; k++) {
            if (k==i || k==j) continue;
            int p=edge[i][k],q=edge[j][k];
            assert(bool(p)==bool(q));
            if (!p) continue;
            if (flag) solver.clause(flag,p,-q);
            else solver.clause(p,-q);
            int v=++variables;
            if (flag) {
                solver.clause(-v,flag,p);
                solver.clause(-v,flag,-q);
            } else {
                solver.clause(-v,p);
                solver.clause(-v,-q);
            }
            flag=v;
        }
    }

    void square(int i,int j,int k,int l) {
        vector<int> f;
        for (auto [a,b]:{pair{i,k},pair{j,k},pair{i,l},pair{j,l}}) {
            if (edge[a][b]) f.push_back(-edge[a][b]);
            else if (!(g[a]&bit(b))) return;
        }
        solver.clause(f);
    }

    void setup() {
        fill_n(g,n,0);
        for (int j=0; j<12; j++) for (Mask s=bases[j]; s; s&=s-1) {
            int i=first(s);
            g[i]|=bases[j]^bit(i);
            owner[i]|=bit(j);
            if (popcount(owner[i])==2) shared|=bit(i);
        }
        for (int i=0; i<n; i++) {
            assert(popcount(owner[i])==1 || popcount(owner[i])==2);
            Mask near=bit(i);
            for (int d=0; d<3; d++) for (Mask q=near; q; q&=q-1) near|=g[first(q)];
            if (first_side&bit(i)) near|=second_side;
            if (second_side&bit(i)) near|=first_side;
            for (Mask q=(bit(i)-1)&~near; q; q&=q-1)
                edge[i][first(q)]=edge[first(q)][i]=++variables;
        }
        for (int i=0; i<n; i++) for (int j=0; j<i; j++)
            if (owner[i]==owner[j] && popcount(owner[i])==1 &&
                ((first_side>>i&1)==(first_side>>j&1)) &&
                ((second_side>>i&1)==(second_side>>j&1))) order(j,i);

        for (int i=0; i<n; i++) {
            if (!(shared&bit(i)) || popcount(g[i]&shared)<=1) {
                vector<int> m;
                for (int j=0; j<n; j++) if (edge[i][j]) m.push_back(edge[i][j]);
                solver.clause(m);
            }
            if (marks&bit(i)) for (Mask side:{first_side,second_side}) if (!(g[i]&side)) {
                vector<int> p;
                for (Mask q=side; q; q&=q-1)
                    if (edge[i][first(q)]) p.push_back(edge[i][first(q)]);
                solver.clause(p);
            }
        }

        // All four-cycles and new triangles. Two existing edges
        // of a new triangle would have prevented the third variable.
        for (int i=0; i<n; i++) for (int j=0; j<i; j++) {
            for (int k=0; k<n; k++) if (k!=i && k!=j) {
                if (k<j && edge[i][j] && edge[j][k] && edge[i][k])
                    solver.clause(-edge[i][j],-edge[j][k],-edge[i][k]);
                for (int l=0; l<k; l++) if (l!=i && l!=j && i>k) square(i,j,k,l);
            }
        }
        for (int i=0; i<n; i++) for (Mask q=g[i]&(bit(i)-1); q; q&=q-1)
            for (int k=0; k<n; k++) if (edge[i][k] && edge[first(q)][k])
                solver.clause(-edge[i][k],-edge[first(q)][k]);
        boundary();
    }

    long long run() {
        solver.set("quiet",1);
        setup();
        long long models=0;
        for (;;) {
            int result=solver.solve();
            if (result==20) return models;
            assert(result==10);
            ++models;
            vector<int> block;
            for (int i=0; i<n; i++) for (int j=0; j<i; j++)
                if (edge[i][j] && solver.val(edge[i][j])>0) {
                    block.push_back(-edge[i][j]);
                    g[i]|=bit(j);
                    g[j]|=bit(i);
                }
            assert(!paths<31>());
            for (int i=0; i<n; i++) for (int j=0; j<i; j++) if (edge[i][j]) {
                g[i]&=~bit(j);
                g[j]&=~bit(i);
            }
            solver.clause(block);
        }
    }
};
} // namespace

int main() {
    bases.resize(12);
    int index;
    long long counts[31][8]{}, models[31][8]{};
    while (cin>>index>>n) {
        assert(n==29 || n==30);
        for (Mask& v:bases) {
            cin>>v;
            assert(cin && popcount(v)==3 && !(v>>n));
        }
        Search s;
        Mask& r=s.marks;
        Mask& a=s.first_side;
        Mask& b=s.second_side;
        cin>>r>>a>>b;
        assert(cin && (r|a|b)==bit(n)-1 && !(a&b) && !(r&(a|b)));
        assert(popcount(r|a)<=18 && popcount(r|b)<=18 && popcount(r)>=5);
        for (Mask v:bases) assert(!(v&a) || !(v&b));
        ++counts[n][popcount(r)];
        models[n][popcount(r)]+=s.run();
    }
    assert(cin.eof());
    for (int i:{29,30}) for (int j=5; j<=7; j++) if (counts[i][j])
        cout<<i<<" "<<j<<" "<<counts[i][j]<<" "<<models[i][j]<<"\n";
}
