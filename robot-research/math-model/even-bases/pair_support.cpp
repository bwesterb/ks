// 057zzbd. Shortest binary row sums supported on a pair.
#include "frame_profile.hpp"

namespace {
int T, n, k, p;
U marks;
Set shapes, partial, leaves;
uint64_t emitted;

// Both odd rays are installed. Any remaining ray has nonnegative
// weight, so the mate-excess bounds here can only increase later.
bool valid(const Node& z) {
    for (int i=0; i<z.used; i++) {
        int r=cnt(z.rays[i]), d=0;
        if (r<3) continue;
        for (U p=z.rays[i]; p; p&=p-1) d+=z.weight(fst(p))-(r-2);
        int private_mates=cnt(z.rays[i] & (bit(p)-1));
        int possible_loss=p-private_mates;
        if (1+6*r+2*d>n || 5*r+2*d-possible_loss+(possible_loss>0)>T)
            return false;
    }
    return true;
}

void ordinary(const Node& z) {
    U avail=z.available(T);
    if (!avail) {
        // The large order-31 profiles may repeat a list after a
        // cache reset. This only adds work to the later checks.
        if (leaves.size()==2000000) leaves.clear();
        if (leaves.insert(key(z.g,T,marks)).second) {
            emitted++;
            z.emit(n);
        }
        return;
    }
    int best=-1, score=100000;
    U cand=0;
    for (U t=avail; t; t&=t-1) {
        int i=fst(t);
        U c=z.far(i)&avail;
        if (marks&bit(i)) c&=~marks;
        if (cnt(c)<z.room[i]) return;
        int cost=100*(cnt(c)-z.room[i])-10*(z.g[i]!=0)
                 -5*bool(bit(i)&marks)-z.room[i];
        if (cost<score) {
            score=cost;
            best=i;
            cand=c;
        }
    }
    if (z.used>k+2 && z.used<n-6) {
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
    if (z.used==k+2) {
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
            U far=c&z.far(i);
            if (marks&bit(i)) far&=~marks;
            self(self,t|bit(i),far,left-1);
        }
    };
    install(install,0,z.available(T),4);
}
}

int main(int argc, char** argv) {
    int lo=argc>1 ? stoi(argv[1]) : 25;
    int hi=argc>2 ? stoi(argv[2]) : 27;
    assert(lo>=25 && hi<=31);
    auto generate=[&](int r,int s) {
        p=(r==1)+(s==1);
        for (T=6; T<=26; T+=2) for (k=0; k<=T; k++) {
            n=(3*T-r-s+4-2*k)/2;
            if (n<lo || n>hi || T>n-5 || 4*k+r+s>3*T) continue;
            emitted=0;
            shapes.clear();
            leaves.clear();
            Node z;
            marks=bit(r+s)-1;
            z.add(bit(r)-1);
            z.add(marks^(bit(r)-1));
            if (valid(z)) high(z);
            if (emitted) cerr<<n<<' '<<T<<' '<<r<<' '<<s<<' '<<k<<' '<<emitted<<'\n';
        }
    };
    if (hi<=30) {
        // Preserve the deterministic numbering of the charts in 057zzbd.
        generate(3,3);
        generate(1,3);
        generate(1,1);
    } else {
        for (int r=1; r<=5; r+=2) for (int s=r; s<=5; s+=2) generate(r,s);
    }
}
