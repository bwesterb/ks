// Strict projections and sign consistency adapted from
// ../flat-winners/check_37.cpp. Both tests also apply to partial graphs.

int cycle_root() {
    // At root v, each base touching v but not containing it contributes
    // a pair with complementary squared overlaps. Whenever x,y are
    // adjacent endpoints outside a pair, p(x)<p(mate(y)).

    for (int v=0;v<29;v++) {
        int todo=0, mate[29];
        for (int b=0;b<11;b++) {
            int z=ba[b];
            if (z&bit(v)) continue;
            int touched=z&G[v];
            if (!touched) continue;
            int pair=z^touched;
            assert(!(todo&pair) && __builtin_popcount(pair)==2);
            LOOP(i,pair) mate[i]=pair^bit(i);
            todo|=pair;
        }
        if (__builtin_popcount(todo)<6) continue;
        int all=todo;
        while (todo) {
            int next=0;
            LOOP(x,todo) {
                LOOP(y,G[x]&all&~mate[x]) if (mate[y]&todo) {
                    next|=bit(x);
                    break;
                }
            }
            if (next==todo) return v;
            todo=next;
        }
    }
    return -1;
}
// Sign consistency on a partial graph. Bit 0 is the affine term and
// bits 1..406 are the negative signs of all unordered pairs of rays.
bool sign_contradiction() {
    using Row=bitset<407>;
    array<Row,407> pivot{};
    auto entry=[](Row &r,int a,int b) {
        if (a==b) return; // inner product with itself is positive
        if (a<b) swap(a,b);
        r.flip(1+a*(a-1)/2+b);
    };
    auto incompatible=[&](Row r) {
        for (int i=406;i>0;i--) if (r[i]) {
            if (!pivot[i][i]) { pivot[i]=r; return false; }
            r^=pivot[i];
        }
        return bool(r[0]);
    };
    for (int u=0;u<29;u++) LOOP(v,G[u]) if (u<int(v)) {
        // For a in u's perpendicular plane and b in v's, a.b is
        // just the product of their coordinates on the common normal.
        int X=G[u]^bit(v),Y=G[v]^bit(u);
        int x=__builtin_ctz(X),y=__builtin_ctz(Y);
        LOOP(a,X^bit(x)) LOOP(b,Y^bit(y)) {
            Row r;
            entry(r,x,y); entry(r,x,b); entry(r,a,y); entry(r,a,b);
            if (incompatible(r)) return true;
        }
        for (int basis:ba) {
            // If exactly two products in the expansion of u.v are
            // nonzero then their signs are opposite.
            int both=basis&~(G[u]|G[v]);
            if (__builtin_popcount(both)!=2) continue;
            Row r;
            r.set(0);
            LOOP(i,both) { entry(r,u,i); entry(r,v,i); }
            if (incompatible(r)) return true;
        }
    }
    return false;
}
