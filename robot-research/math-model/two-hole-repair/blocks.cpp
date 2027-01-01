// 107c. The driver extracts the graph parser and labelling routine from 107.
// Only the labelled subgraph enters the three-edge path test below.
#include "orders.hpp"
#include <set>

struct Blocks {
    const Problem& g;
    Mask active;
    int label[32]{}, wedge[32][32]{}, flip[32][32]{};
    int axis[32][3]{}, row[32][32]{};
    bool known[32][32]{};
    Path ref[32][32]{};
    Parity sys;

    explicit Blocks(const Problem& g): g(g), active(g.group[0]|g.group[1]|g.group[2]) {
        for (int a=0; a<3; a++) for (Mask v=g.group[a]; v; v&=v-1)
            label[first(v)]=a;
    }

    int var() {
        assert(sys.m+1<W);
        return ++sys.m;
    }

    bool labelled_part() {
        // Edges and wedges internal to the labelled subgraph.
        for (Mask vx=active; vx; vx&=vx-1) {
            int x=first(vx);
            for (Mask v=g.nbr[x]&active; v; v&=v-1) for (Mask w=v&(v-1); w; w&=w-1) {
                int i=first(v), j=first(w);
                if (label[i]==label[j]) wedge[i][j]=wedge[j][i]=var();
                else flip[i][j]=((label[x]+1)%3==label[i]);
                flip[j][i]=flip[i][j]^1;
            }
        }
        // Three-edge paths i,x,y,j. A return has positive dot product.
        for (Mask vx=active; vx; vx&=vx-1) {
            int x=first(vx);
            for (Mask vy=g.nbr[x]&active&(bit(x)-1); vy; vy&=vy-1) {
                int y=first(vy);
                for (Mask v=g.nbr[x]&active&~bit(y); v; v&=v-1)
                for (Mask w=g.nbr[y]&active&~bit(x); w; w&=w-1) {
                    int i=first(v), j=first(w);
                    int a=wedge[i][y], b=wedge[x][j], f=flip[i][y]^flip[x][j];
                    if (i==j || known[i][j]) {
                        auto [c,d,r]=ref[i][j];
                        if (!sys.insert(a,b,c,d,f^r)) return false;
                    } else {
                        ref[i][j]=ref[j][i]={a,b,f};
                        known[i][j]=known[j][i]=true;
                    }
                }
            }
        }
        return true;
    }

    bool neighbours(bool complete) {
        for (Mask holes=g.all^active; holes; holes&=holes-1) {
            int x=first(holes), same[32][32]{};
            // Orient the hole so its last coordinate is positive.
            if (!complete) for (int i=0; i<2; i++) axis[x][i]=var();
            for (int i=0; i<3; i++) assert(g.nbr[x]&g.group[i]);
            for (Mask vt=active; vt; vt&=vt-1) {
                int t=first(vt);
                Mask seen=g.nbr[t]&g.nbr[x]&active;
                if (!seen) continue;
                assert(popcount(seen)==1);
                int m=first(seen), a=label[m];
                if (!complete) row[x][t]=var();
                for (Mask vy=g.nbr[x]&active&~seen; vy; vy&=vy-1) {
                    int y=first(vy), b=label[y];
                    if (!complete && a==b) continue;
                    if (t!=y && !known[t][y]) {
                        if (!complete) continue;
                        ref[t][y]=ref[y][t]={var(),0,0};
                        known[t][y]=known[y][t]=true;
                    }
                    auto [u,v,f]=ref[t][y];
                    int r=row[x][t];
                    if (a==b) {
                        if (!same[m][y]) same[m][y]=same[y][m]=var();
                        if (!sys.insert(u,v,r,same[m][y],f^(m>y))) return false;
                    } else if (!sys.insert(u,v,r,axis[x][3-a-b],f^(b==(a+1)%3)))
                        return false;
                }
            }
        }
        return true;
    }

    string key() const {
        string w(g.n,'x');
        for (Mask v=active; v; v&=v-1) w[first(v)]='0'+label[first(v)];
        return w;
    }
};

int main() {
    string s;
    while (cin>>s) {
        Problem g(s);
        bool single=(g.n==31);
        if (!single && (*min_element(g.mult,g.mult+g.n)<1
                  || *max_element(g.mult,g.mult+g.n)>2)) continue;
        if (*min_element(g.degree,g.degree+g.n)<3) continue;
        if (g.selection(bit(g.t)-1,g.all)) continue;
        long long raw=0, part=0, mixed=0;
        set<string> valid;
        auto check=[&]() {
            raw++;
            Blocks b(g);
            if (!b.labelled_part()) return false;
            part++;
            if (!b.neighbours(false)) return false;
            mixed++;
            if (b.neighbours(true)) {
                bool fresh=valid.insert(b.key()).second;
                assert(fresh);
            }
            return false;
        };
        g.holes(single,check);
        cout<<s<<" "<<g.n<<" "<<g.t<<" "<<g.m<<" "<<raw<<" "<<part<<" "<<mixed;
        for (auto& w:valid) cout<<" "<<w;
        cout<<"\n";
    }
}
