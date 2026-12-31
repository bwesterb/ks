// 057zzf. Two perpendicular forced zeros on a set of 22 rays.
// The residual vertices are 0..15 and the four labels are 16..19.
// The two forced zeros are 20,21, with a formal completion at 22.
#include "../squared_intervals.hpp"
#include <bit>
#include <iostream>
#include <tuple>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

using namespace std;
using B = cosine::Mask;
using Graph = array<B,23>;
constexpr B bit(int x) { return B(1)<<x; }
constexpr B P=bit(16)-1, M=bit(20)-1, H=M^P;
int first(B x) { return countr_zero(x); }
void edge(Graph& g,int i,int j) {
    g[i]|=bit(j);
    g[j]|=bit(i);
}
void triple(Graph& g,int i,int j,int k) {
    edge(g,i,j);
    edge(g,i,k);
    edge(g,j,k);
}
B near(const Graph& g,B x) {
    B z=0;
    for (; x; x&=x-1) z|=g[first(x)];
    return z;
}
B far(const Graph& g,int i) {
    B z=bit(i)|g[i];
    z|=near(g,z);
    z|=near(g,z);
    return M&~z;
}

struct Search {
    vector<B> contexts,rows;
    long long initial=0,patterns=0,total=0,nodes=0,tests=0;
    cosine::Test test;

    void choices(const Graph& g,B yes,B no) {
        for (B c:contexts) if (!(c&yes)) {
            for (B z=c&~no; z; z&=z-1) {
                int i=first(z);
                choices(g,yes|bit(i),no|g[i]|(c==H?H:0));
            }
            return;
        }
        rows.push_back(yes);
    }

    // One further edge within each surviving row must be present.
    // Branch on the shortest list. The label row enforces exactly one
    // of the four labels, so there is no label-label candidate.
    void close(const Graph& g) {
        nodes++;
        B adj[20];
        for (int i=0; i<20; i++) adj[i]=far(g,i);
        int n=1000;
        pair<int,int> pick[210];
        for (B r:rows) {
            if (near(g,r)&r) continue;
            int k=0;
            pair<int,int> w[210];
            for (B t=r; t && k<n; t&=t-1) {
                int i=first(t);
                for (B u=t&adj[i]; u && k<n; u&=u-1) w[k++]={i,first(u)};
            }
            if (!k) return;
            if (k<n) {
                copy(w,w+k,pick);
                n=k;
            }
        }
        if (n==1000) {
            tests++;
            assert(test.refuted(23,g.data(),1));
            return;
        }
        for (int z=0; z<n; z++) {
            auto [i,j]=pick[z];
            Graph h=g;
            edge(h,i,j);
            close(h);
        }
    }

    // Insert the complete list of residual triples in increasing order.
    void add(const Graph& g,B missing,int start) {
        if (!missing) {
            patterns++;
            rows.clear();
            choices(g,0,0);
            total+=rows.size();
            close(g);
        }
        B f[16];
        for (int i=0; i<16; i++) f[i]=far(g,i)&P&~(bit(i+1)-1);
        for (int i=start/256; i<16; i++) for (B s=f[i]; s; s&=s-1) {
            int j=first(s);
            for (B t=f[i]&f[j]; t; t&=t-1) {
                int k=first(t);
                int pos=256*i+16*j+k;
                if (pos<start) continue;
                Graph h=g;
                triple(h,i,j,k);
                B q=bit(i)|bit(j)|bit(k);
                contexts.push_back(q);
                add(h,missing&~q,pos+1);
                contexts.pop_back();
            }
        }
    }

    void mark(array<int,4> count,array<int,4> occ) {
        auto [a,b,c,d]=count;
        auto [p,q,r,s]=occ;
        int n=p+q+r+s;
        if (2*(a+b+c+d)-n>16) return;
        if (a<p+q || b<r+s || c<p+r || d<q+s) return;
        if (a==b && tie(p,q)<tie(r,s)) return;
        if (c==d && tie(p,r)<tie(q,s)) return;
        if (a==c && b==d && q<r) return;
        Graph g{};
        triple(g,20,21,22);
        triple(g,20,16,17);
        triple(g,21,18,19);
        int next=n;
        for (int i=0; i<4; i++) {
            int z=0;
            for (int j=0; j<4; j++) if (occ[j]) {
                if ((i<2?j/2:j%2)==i%2) {
                    triple(g,16+i,z,next++);
                    --count[i];
                }
                z++;
            }
            for (int j=0; j<count[i]; j++) {
                triple(g,16+i,next,next+1);
                next+=2;
            }
        }
        initial++;
        contexts={H};
        for (int z=16; z<20; z++) for (B t=g[z]&P; t; t&=t-1) {
            int i=first(t);
            for (B u=t&g[i]; u; u&=u-1)
                contexts.push_back(bit(z)|bit(i)|bit(first(u)));
        }
        add(g,P&~(bit(next)-1),0);
    }

    void run() {
        for (int l=4; l<=6; l++) for (int r=4; r<=l && l+r<=10; r++)
        for (int a=(l+1)/2; a<l; a++) for (int c=(r+1)/2; c<r; c++) {
            if (l==r && a<c) continue;
            for (int i=0; i<16; i++)
                mark({a,l-a,c,r-c},{i&1,i>>1&1,i>>2&1,i>>3&1});
        }
        cout<<"initial "<<initial<<" patterns "<<patterns<<" rows "<<total
            <<" nodes "<<nodes<<" tests "<<tests<<endl;
    }
};

int main() { Search{}.run(); }
