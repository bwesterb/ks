// 057zd. C++17. Input from quadrant_orders.py.
// Try to block every colouring with the chosen ray X at zero.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>

using namespace std;
using Z = uint64_t;
#ifdef KS_ELEVEN_HORIZONTALS
constexpr int H = 31, X = 40, V = 43;
#else
constexpr int H = 32, X = 40, V = 43;
#endif
constexpr int E = 256, W = E/64;
constexpr Z bit(int i) { return Z(1) << i; }
int low(Z m) { return __builtin_ctzll(m); }

struct Bits {
    Z data[W] = {};

    void set(int i) { data[i/64] |= bit(i%64); }
    void clear(int i) { data[i/64] &= ~bit(i%64); }
    Bits operator&(const Bits& x) const {
        Bits y;
        for (int i=0; i<W; ++i) y.data[i] = data[i] & x.data[i];
        return y;
    }
    bool any() const {
        Z x=0;
        for (Z z : data) x |= z;
        return x != 0;
    }
    int first() const {
        for (int i=0; i<W; ++i) if (data[i]) return 64*i+low(data[i]);
        return -1;
    }
    int count() const {
        int n=0;
        for (Z z : data) n += __builtin_popcountll(z);
        return n;
    }
};

struct Search {
    // 0..14 are untouched. Side i has horizontal H+i, the two
    // options 15+2i,16+2i and extra neighbour z[i]. X+1,X+2 are
    // the two mates of X. The other active variables stop at m-1.
    int s, h, m, base[15], z[8];
    int residue[V], quadrant[V], side[V][V];
    Z adj[V], initial[2][V], known[V];
    int from[E], to[E], index[32][32];
    int edges, rows;
    Bits allow, clauses[16000];
    Z nodes;

    int orientation(int i, int j) const {
        int d = (quadrant[j]-quadrant[i]+4)%4;
        if (d==1) return 1;
        if (d==3) return -1;
        return ((residue[j]>residue[i])-(residue[j]<residue[i]))*(d==0?1:-1);
    }
    void initial_signs() {
        for (int i=0; i<V; ++i) for (int j=0; j<V; ++j) {
            auto present = [&](int t){
                return t<m || (t>=H && t<H+h) || t>X;
            };
            if (!present(i) || !present(j)) continue;
            side[i][j] = orientation(i,j);
            int d=(quadrant[j]-quadrant[i]+4)%4;
            int c = d==0 ? 1 : d==2 ? -1 :
                ((residue[j]>residue[i])-(residue[j]<residue[i]))*(d==1?-1:1);
            if (c>0 || (c==0 && i<H && j<H)) initial[0][i] |= bit(j);
            if (c<0 && (i>=H || j>=H)) initial[1][i] |= bit(j);
        }
    }

    // Sign of the dot product at the ends of a three-edge walk
    // a--i--j--b, with i,j active. The vectors in a walk lie in
    // the two perpendicular planes normal to i,j.
    bool signs(bool cones) {
        Z val[2][V];
        for (int p : {0,1}) copy_n(initial[p], V, val[p]);
        for (int i=0; i<m; ++i) {
            Z later = adj[i] & (bit(m)-bit(i+1));
            for (Z t=later; t; t&=t-1) {
                int j=low(t);
                for (Z u=adj[i]^bit(j); u; u&=u-1) {
                    int a=low(u);
                    for (Z w=adj[j]^bit(i); w; w&=w-1) {
                        int b=low(w);
                        int sc=side[a][j]*side[i][b];
                        assert(sc);
                        int p=(sc<0);
                        if (val[p^1][a]&bit(b)) return false;
                        val[p][a] |= bit(b);
                        val[p][b] |= bit(a);
                    }
                }
            }
        }
        // In the second pass also use all triples of neighbours
        // of each active ray. A common sign for both terms of the
        // linear combination forces that sign on the third row.
        bool changed=cones;
        while (changed) {
            changed=false;
            for (int i=0; i<m; ++i) for (Z u=adj[i]; u; u&=u-1) {
                int a=low(u);
                for (Z v=u&(u-1); v; v&=v-1) {
                    int b=low(v);
                    for (Z t=adj[i]^bit(a)^bit(b); t; t&=t-1) {
                        int c=low(t);
                        int f=side[c][b]*side[a][b];
                        int g=side[a][c]*side[a][b];
                        assert(f && g);
                        for (int p : {0,1}) {
                            Z x=val[p^(f<0)][a], y=val[p^(g<0)][b];
                            Z add=(x&y) | (x&adj[b]) | (y&adj[a]);
                            if (add & (val[p^1][c]|adj[c])) return false;
                            add &= ~val[p][c];
                            if (add) {
                                changed=true;
                                val[p][c] |= add;
                                for (Z w=add; w; w&=w-1) val[p][low(w)] |= bit(c);
                            }
                        }
                    }
                }
            }
        }
        for (int i=0; i<m; ++i) known[i]=val[0][i] | val[1][i];
        return true;
    }

    void link(int a, int b) {
        adj[a] |= bit(b);
        adj[b] |= bit(a);
    }
    void unlink(int a, int b) {
        adj[a] ^= bit(b);
        adj[b] ^= bit(a);
    }
    void triple(int a, int b, int c) {
        link(a,b); link(a,c); link(b,c);
    }
    bool possible(int i, int j) const {
        if (adj[i] & (bit(j)|adj[j])) return false;
        for (Z w=adj[i]; w; w&=w-1) if (adj[low(w)] & adj[j]) return false;
        return true;
    }

    void record(Z sel) {
        assert(rows<16000);
        Bits& row=clauses[rows++];
        row={};
        for (Z w=sel; w; w&=w-1) for (Z v=w&(w-1); v; v&=v-1) {
            int k=index[low(w)][low(v)];
            if (k>=0) row.set(k);
        }
    }
    void choose(int mate, int t, Z sel) {
        if (t==5+h) {record(sel); return;}
        if (t<5) {
            for (int j=0; j<3; ++j) {
                int i=base[3*t+j];
                if (!(adj[mate]&bit(i))) choose(mate,t+1,sel|bit(i));
            }
        } else if (!(sel&bit(z[t-5]))) {
            choose(mate,t+1,sel); // choose the side's horizontal
        } else {
            for (int i : {15+2*(t-5),16+2*(t-5)}) choose(mate,t+1,sel|bit(i));
        }
    }

    bool setup() {
        if (!(cin>>s)) return false;
        assert(2<=s && s<=5);
        for (int& i : base) {cin>>i; assert(0<=i && i<15);}
        cin>>h;
        assert(0<=h && h<=8);
        int n=15-s;
        m=15+2*h;
        for (int i=0; i<h; ++i) {cin>>z[i]; assert(0<=z[i] && z[i]<n);}
        assert(cin);
        for (int i=0; i<V; ++i) {
            adj[i]=initial[0][i]=initial[1][i]=0;
            residue[i]=quadrant[i]=0;
        }
        edges=rows=0;
        nodes=0;
        allow={};
        triple(X,X+1,X+2);
        quadrant[X+1]=1;
        residue[X+1]=residue[X+2]=-1;
        for (int i=0; i<15; i+=3) triple(base[i],base[i+1],base[i+2]);
        for (int i=0; i<n; ++i) {
            quadrant[i]=(s+i)%4;
            residue[i]=i;
        }
        for (int i=0; i<s; ++i) {
            link(X+1+i%2,n+i);
            quadrant[n+i]=i%4;
            residue[n+i]=-1;
        }
        for (int i=0; i<h; ++i) {
            int a=15+2*i;
            triple(a,a+1,H+i);
            link(X,H+i);
            link(H+i,z[i]);
            quadrant[a]=quadrant[z[i]];
            quadrant[a+1]=(quadrant[a]+2)%4;
            quadrant[H+i]=(quadrant[a]+1)%4;
            residue[a]=residue[a+1]=residue[H+i]=residue[z[i]];
        }
        initial_signs();
        for (int i=0; i<m; ++i) for (int j=i+1; j<m; ++j) {
            index[i][j]=-1;
            if (residue[i]==residue[j] || (initial[0][i]&bit(j))) continue;
            if (!possible(i,j)) continue;
            assert(edges<E);
            index[i][j]=edges;
            from[edges]=i;
            to[edges]=j;
            allow.set(edges++);
        }
        choose(X+1,0,0);
        choose(X+2,0,0);
        sort(clauses,clauses+rows,[](const Bits& a, const Bits& b){
            return a.count()<b.count();
        });
        return true;
    }

    bool search(Bits available, Bits selected, bool cones) {
        ++nodes;
        if (!signs(cones)) return false;
        for (Bits c=available; c.any();) {
            int k=c.first();
            c.clear(k);
            if (known[from[k]]&bit(to[k])) available.clear(k);
        }
        Bits split;
        int best=E+1;
        for (int i=0; i<rows; ++i) {
            if ((clauses[i]&selected).any()) continue;
            Bits t=clauses[i]&available;
            int len=t.count();
            if (len==0) return false;
            if (len<best) {
                best=len;
                split=t;
                if (len==1) break;
            }
        }
        if (!split.any()) return true;
        while (split.any()) {
            int k=split.first();
            split.clear(k);
            available.clear(k);
            link(from[k],to[k]);
            Bits child=available, used=selected;
            used.set(k);
            for (Bits c=child; c.any();) {
                int e=c.first();
                c.clear(e);
                if (!possible(from[e],to[e])) child.clear(e);
            }
            bool hit=search(child,used,cones);
            unlink(from[k],to[k]);
            if (hit) return true;
        }
        return false;
    }
};

#ifndef KS_NO_PROJECTION_MAIN
int main() {
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    static Search test;
    Z cases[9][6]={}, repeat[9][6]={}, total[2]={}, left=0;
    while (test.setup()) {
        ++cases[test.h][test.s];
        bool hit=test.search(test.allow,{},false);
        total[0]+=test.nodes;
        if (!hit) continue;
        ++repeat[test.h][test.s];
        test.nodes=0;
        if (test.search(test.allow,{},true)) {
            ++left;
            cerr<<"Unresolved "<<test.s;
            for (int t : test.base) cerr<<" "<<t;
            cerr<<" "<<test.h;
            for (int i=0; i<test.h; ++i) cerr<<" "<<test.z[i];
            cerr<<endl;
        }
        total[1]+=test.nodes;
    }
    assert(cin.eof() && total[0]);
    cout<<"h s forms second_pass\n";
    for (int h=0; h<=8; ++h) for (int s=2; s<=5; ++s) {
        if (cases[h][s]) cout<<h<<" "<<s<<" "<<cases[h][s]<<" "<<repeat[h][s]<<"\n";
    }
    cout<<"Nodes "<<total[0]<<" "<<total[1]<<" unresolved "<<left<<endl;
    return left?1:0;
}
#endif
