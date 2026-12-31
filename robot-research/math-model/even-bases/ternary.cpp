// 057zzav. Enumerate possible supports of an exceptional ternary
// dependence. The output is a stream of ray graphs in graph6.
#include "frame_profile.hpp"

int n, m, h, k, l, ha, la, T, cap;
U A, B;
Set shapes, edges;
uint64_t profiles, starts, nodes, total;

// Join every ordinary twofold ray across signs.
void finish(const Node& z) {
    nodes++;
    U avail=z.available(T);
    if (!avail) {
        z.emit(n);
        total++;
        return;
    }
    int best=-1, score=100000;
    U candidates=0;
    for (U t=avail; t; t&=t-1) {
        int i=fst(t);
        U p=z.far(i)&avail&((A&bit(i)) ? B : A);
        if (cnt(p)<z.room[i]) return;
        int x=100*(cnt(p)-z.room[i])-10*(z.g[i]!=0)-z.room[i];
        if (x<score) {
            score=x;
            best=i;
            candidates=p;
        }
    }
    if (z.used<n-6 && !edges.insert(key(z.g,T,A)).second) return;
    auto complete=[&](auto&& self, const Node& r, U p)->void {
        if (!r.room[best]) {
            finish(r);
            return;
        }
        bool isolated=false;
        while (cnt(p)>=r.room[best]) {
            int j=fst(p);
            p^=bit(j);
            if (!r.g[j] && exchange(isolated,true)) continue;
            Node o=r;
            o.add(bit(best)|bit(j));
            self(self,o,p&o.far(best));
        }
    };
    complete(complete,z,candidates);
}

void generate(const Node& z) {
    if (!shapes.insert(key(z.g,T,A)).second) return;
    if (z.used==k+h+l) {
        starts++;
        edges.clear();
        finish(z);
        return;
    }
    int p,q;
    if (z.used<l) {
        p=z.used<la ? 4 : 1;
        q=5-p;
    } else if (z.used<l+k) p=q=2;
    else {
        p=z.used<l+k+ha ? 3 : 0;
        q=3-p;
    }
    // Positive signs have the lowest indices. Pick the clique
    // in increasing order. Unused vertices of one sign are twins.
    auto clique=[&](auto&& self, U t, U c, int p, int q)->void {
        if (cnt(c&A)<p || cnt(c&B)<q) return;
        if (!p && !q) {
            Node r=z;
            r.add(t);
            if (r.valid(n,T,cap)) generate(r);
            return;
        }
        bool isolated=false;
        for (U a=c&(p ? A : B); a; a&=a-1) {
            int i=fst(a);
            if (!z.g[i] && exchange(isolated,true)) continue;
            U free=c&z.far(i)&~(bit(i+1)-1);
            self(self,t|bit(i),free,p-(p>0),q-(p==0));
        }
    };
    clique(clique,0,z.available(T),p,q);
}

int main() {
    for (n=1; n<=31; n++)
    for (h=0; h<=n; h++)
    for (k=0; k<=n-h; k++)
    for (l=0; l<=n-h-k; l++) {
        m=n-h-k-l;
        if (h+l<4) continue;
        int W=3*h+4*k+5*l;
        if ((2*m+W)%3) continue;
        T=(2*m+W)/3;
        if (T>n-5) continue;
        int r=l ? 5 : k ? 4 : 3;
        if (T<5*r || n<1+6*r) continue;
        if (T==5*r && n>1+6*r) continue;
        cap=((n-15)*(h+2*k+3*l))/6-(h+4*k+9*l);
        if (max({0,W-T,2*W-3*T})>cap) continue;
        for (ha=0; ha<=h; ha++)
        for (la=0; la<=l; la++) {
            if (pair(ha+la,ha)<pair(h-ha+l-la,h-ha)) continue;
            // Each positive basis needs three positive slots.
            assert((m+2*k+l)%3==0);
            int ta=(m+2*k+l)/3+ha+la;
            A=bit(ta)-1;
            B=(bit(T)-1)^A;
            shapes.clear();
            profiles++;
            generate(Node());
        }
    }
    cerr<<"profiles "<<profiles<<" starts "<<starts<<" nodes "<<nodes
        <<" graphs "<<total<<"\n";
}
