// 057zzba. One odd multiplicity on 25 to 31 covered rays.
// A vertex is a basis. Each ray installs its entire clique at once.
#include "frame_profile.hpp"

namespace {
int T, n, k;
U marks;
Set shapes, partial, leaves;

// The odd ray is already installed. Any remaining ray has nonnegative
// weight, so the mate-excess bounds here can only increase later.
bool valid(const Node& z) {
    for (int i=0; i<z.used; i++) {
        int r=cnt(z.rays[i]), d=0;
        if (r<3) continue;
        for (U p=z.rays[i]; p; p&=p-1) d+=z.weight(fst(p))-(r-2);
        if (1+6*r+2*d>n || 5*r+2*d>T) return false;
    }
    return true;
}

void ordinary(const Node& z) {
    U avail=z.available(T);
    if (!avail) {
        if (leaves.insert(key(z.g,T,marks)).second) z.emit(n);
        return;
    }
    int best=-1, score=100000;
    U cand=0;
    for (U t=avail; t; t&=t-1) {
        int i=fst(t);
        U c=z.far(i)&avail;
        if (cnt(c)<z.room[i]) return;
        int cost=100*(cnt(c)-z.room[i])-10*(z.g[i]!=0)
                 -5*bool(bit(i)&marks)-z.room[i];
        if (cost<score) {
            score=cost;
            best=i;
            cand=c;
        }
    }
    if (z.used>k+1 && z.used<n-6) {
        if (partial.size()>=750000) partial.clear();
        if (!partial.insert(key(z.g,T,marks)).second) return;
    }
    auto fill=[&](auto&& self, const Node& r, U c)->void {
        if (!r.room[best]) {
            ordinary(r);
            return;
        }
        bool isolated=false;
        while (cnt(c)>=r.room[best]) {
            int j=fst(c);
            c^=bit(j);
            if (!r.g[j] && !(marks&bit(j)) && exchange(isolated,true)) continue;
            Node o=r;
            o.add(bit(best)|bit(j));
            self(self,o,c&o.far(best));
        }
    };
    fill(fill,z,cand);
}

void high(const Node& z) {
    if (!shapes.insert(key(z.g,T,marks)).second) return;
    if (z.used==k+1) {
        partial.clear();
        ordinary(z);
        return;
    }
    auto install=[&](auto&& self, U t, U c, int left)->void {
        if (!left) {
            Node o=z;
            o.add(t);
            if (valid(o)) high(o);
            return;
        }
        bool isolated=false;
        while (cnt(c)>=left) {
            int i=fst(c);
            c^=bit(i);
            if (!z.g[i] && !(marks&bit(i)) && exchange(isolated,true)) continue;
            self(self,t|bit(i),c&z.far(i),left-1);
        }
    };
    install(install,0,z.available(T),4);
}
}

int main(int argc, char** argv) {
    bool full=argc==2 && string(argv[1])=="support31";
    for (int r : {1,3,5}) for (T=5; T<=25; T+=2)
    for (k=0; k<=T; k++) {
        n=(3*T-r+2-2*k)/2;
        if (n<25 || n>31 || (n==31)!=full || T>n-5 || 4*k+r>3*T) continue;
        if (k && T<20-2*(r==1)) continue;
        bool exception=r==1 && !k && T==19;
        if (exception!=(argc==2 && string(argv[1])=="exception")) continue;
        shapes.clear();
        leaves.clear();
        Node z;
        marks=bit(r)-1;
        z.add(marks);
        if (valid(z)) high(z);
        if (!leaves.empty()) cerr<<n<<' '<<T<<' '<<r<<' '<<k<<' '<<leaves.size()<<'\n';
    }
}
