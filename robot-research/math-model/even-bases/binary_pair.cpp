// 057zzay. Two odd rays on at most 24 rays in total.
// Use a vertex per basis. Both terminals have been installed before
// the recursion. Mark all vertices in the terminal cliques by loops
// in the relabelling key. Emit the full graphs on rays as graph6.
#include "frame_profile.hpp"

int n,T;
U marks;
Set leaves;

void visit(const Node& z) {
    U avail=z.available(T);
    if (!avail) {
        if (leaves.insert(key(z.g,T,marks)).second) z.emit(n);
        return;
    }
    int best=-1, score=100000;
    U candidates=0;
    for (U t=avail; t; t&=t-1) {
        int i=fst(t);
        U p=z.far(i)&avail;
        if (marks&bit(i)) p &= ~marks;
        if (cnt(p)<z.room[i]) return;
        int cost=100*(cnt(p)-z.room[i])-10*(z.g[i]!=0)
                 -5*bool(bit(i)&marks)-z.room[i];
        if (cost<score) {
            score=cost;
            best=i;
            candidates=p;
        }
    }
    auto complete=[&](auto&& self, const Node& r, U p)->void {
        if (!r.room[best]) {
            visit(r);
            return;
        }
        bool isolated=false;
        while (cnt(p)>=r.room[best]) {
            int j=fst(p);
            p^=bit(j);
            if (!r.g[j] && !(marks&bit(j)) && exchange(isolated,true)) continue;
            Node o=r;
            o.add(bit(best)|bit(j));
            self(self,o,p&o.far(best));
        }
    };
    complete(complete,z,candidates);
}

int main() {
    for (int p=0; p<=2; p++)
    for (T=6; T<=16; T+=2) {
        n=3*T/2-1+p;
        if (n>24 || (p<2 && T<16)) continue;
        int a=p ? 1 : 3, b=p==2 ? 1 : 3;
        marks=bit(a+b)-1;
        Node z;
        z.add(bit(a)-1);
        z.add(marks^(bit(a)-1));
        leaves.clear();
        visit(z);
        cerr<<n<<' '<<T<<' '<<p<<' '<<leaves.size()<<'\n';
    }
}
