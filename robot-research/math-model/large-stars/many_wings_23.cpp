// 057zzg. Apply the 051k search to n=23, r at least three.
// The size check of the old Generate requires n=24. Here the generator
// uses n=23, with exactly the same relabelling and conflict search.
#define main previous_degree_four_main
#include "../connectivity/degree_four.cpp"
#undef main

struct Cases {
    static constexpr int n=23,u=22;
    int r,c,m;
    Stats stats{};
    set<Graph> seen,extras;

    void complete(const Graph& g) {
        if (!extras.insert(key(g,m)).second) return;
        if (!Search::strict(g,n)) return;
        int need=0;
        for (int x=0; x<m; x++) if (size_of(g[x])<3) need++;
        if (need<=4*r) Search(g,n,r,c,stats);
        for (int i=1; i<m; i++) {
            Mask q=neighbours(g,g[i]);
            for (Mask a=(bit(i)-1)&~(g[i]|q|neighbours(g,q)); a; a&=a-1) {
                Graph h=g;
                link(h,i,first(a));
                complete(h);
            }
        }
    }

    Cases(int r,int c) : r(r),c(c),m(u-2*r) {
        assert(3<=r && r<=5 && 0<=c && c<=r && 2*r+2*c<=m);
        Graph g{};
        for (int i=0; i<c; i++) {
            int a=m+2*i,b=a+1;
            link(g,a,u);
            link(g,b,u);
            link(g,a,b);
            for (int j=0; j<4; j++) link(g,4*i+j,a+j/2);
            link(g,4*i,4*i+1);
            link(g,4*i+2,4*i+3);
        }
        visit(g);
        cerr<<"done "<<n<<" "<<r<<" "<<c<<" seen "<<seen.size()<<" ";
        stats.report();
        assert(stats.left==0);
    }

    void visit(const Graph& g) {
        Graph h=g;
        for (int i=0; i<2*c; i++) h[m+i]|=bit(m+i);
        if (!seen.insert(key(h,c?n:m)).second) return;
        if (all_of(g.begin(),g.begin()+m,[](Mask x){return x!=0;})) {
            ++stats.bare;
            if (stats.bare%1000==0) stats.report();
            if (c) Search(g,n,r,c,stats);
            else {
                extras.clear();
                complete(g);
            }
        }
        Mask far[active_limit];
        for (int i=0; i<m; i++) {
            Mask z=bit(i);
            for (int d=0; d<3; d++) z|=neighbours(g,z);
            far[i]=(bit(i)-1)&~z;
        }
        for (int i=2; i<m; i++) for (Mask y=far[i]; y; y&=y-1) {
            int j=first(y);
            for (Mask z=far[i]&far[j]; z; z&=z-1) {
                int l=first(z);
                Graph h=g;
                link(h,i,j);
                link(h,i,l);
                link(h,j,l);
                visit(h);
            }
        }
    }
};

int main() {
    for (int r=5; r>=3; --r)
        for (int c=min(r,11-2*r); c>=0; --c) Cases{r,c};
}
