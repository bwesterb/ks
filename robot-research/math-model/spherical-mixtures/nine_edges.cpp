// 084c. Read the --list output of low_degree_mates.cpp, through order 16.
// C++20 with 128-bit unsigned integers. Use assertions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include "../base-types/dense_signs.hpp"
#define KS_WIDE_INTERVALS
#include "../squared_intervals.hpp"

using namespace std;
using M = uint32_t;
using W = uint64_t;
using Code = __uint128_t;
constexpr M b(int j) { return M(1)<<j; }
#define EACH(i,m) for(M p_##i=(m), i; p_##i && (i=countr_zero(p_##i),true); p_##i&=p_##i-1)
constexpr int N=16;

// The 27 patterns choosing one cell in each column, their transposes,
// and all 36 unordered pairs of cells. Equal masks in the first two
// lists have distinct indices.
M pattern[90];
int indexOf[3][512];
struct Flip {
    int cell[9];
    Code table[12][256]{};
    M move(M m) const {
        M r=0;
        EACH(i,m) r|=b(cell[i]);
        return r;
    }
    Code apply(Code key) const {
        Code result=0;
        for(int j=0;j<12;j++,key>>=8) result|=table[j][key&255];
        return result;
    }
} flips[36];

void init() {
    int k=0;
    for(int q=0;q<3;q++) {
        for(M m=1;m<512;m++) {
            if(q==2) {
                if(popcount(m)!=2) continue;
            } else {
                bool ok=true;
                for(int i=0;i<3;i++)
                    if(popcount(m&((q?7u:73u)<<(q?3*i:i)))!=1) ok=false;
                if(!ok) continue;
            }
            indexOf[q][m]=k;
            pattern[k++]=m;
        }
        assert(k==(q==0?27:q==1?54:90));
    }
    int p[]={0,1,2}, q[]={0,1,2}, count=0;
    do { do {
        Flip& f=flips[count++];
        for(int i=0;i<3;i++) for(int j=0;j<3;j++)
            f.cell[3*i+j]=3*q[j]+p[i];
        for(int i=0;i<90;i++) {
            M m=f.move(pattern[i]);
            int t=indexOf[i<27?1:i<54?0:2][m];
            assert(pattern[t]==m);
            for(M j=0;j<256;j++) if(j&b(i%8))
                f.table[i/8][j]|=Code(1)<<t;
        }
    } while(next_permutation(q,q+3)); } while(next_permutation(p,p+3));
    assert(count==36);
}

struct Graph {
    int n=0;
    M g[N]{};
    vector<M> selections;
};
struct Layout {
    int graph;
    array<uint8_t,9> x;
    M trace(M choice) const {
        M r=0;
        for(int i=0;i<9;i++) if(choice&b(x[i])) r|=b(i);
        return r;
    }
};
struct Bucket {
    vector<Layout> layouts;
    int least=N;
};
vector<Graph> graphs;
map<Code,Bucket> groups;
W counted[N+1]{}, emitted[N+1]{}, no_labels[N+1]{};

struct Side : Graph {
    int t=0, id=-1;
    M mates[N]{}, row[N]{}, occ[N]{}, near[N]{}, labels[3]{}, must=0;
    void visit(M yes,M no) {
        for(int j=0;j<t;j++) if(!(row[j]&yes)) {
            EACH(i,row[j]&~no) visit(yes|b(i),no|g[i]);
            return;
        }
        selections.push_back(yes);
    }
    bool partition(M todo,int i=0) {
        for(M s:selections) if((s&todo)==s && (s&(todo&-todo))) {
            labels[i]=s;
            if(i==2 ? s==todo : partition(todo^s,i+1)) return true;
        }
        return false;
    }
    bool possible() {
        if(t>9) return true;
        Signs s;
        if(!s.init(n,occ,mates,row,g)) return false;
        for(int i=1;i<n;i++) EACH(j,(g[i]^mates[i])&(b(i)-1))
            if(!s.cross(i,j) || !s.paths(i,j,g[i]&~b(j))) return false;
        return true;
    }
    bool hit[N][N][N]{};
    void store(M a,M c,M d) {
        Layout layout{id,{}};
        auto& x=layout.x;
        for(int i=0;i<3;i++) {
            x[3*i]=countr_zero(labels[i]&a);
            x[3*i+1]=countr_zero(labels[i]&c);
            x[3*i+2]=countr_zero(labels[i]&d);
        }
        Code key=0;
        // A selection using only three cells has one per column.
        M once=a|c|d, twice=(a&c)|(a&d)|(c&d);
        for(M y:selections) if(popcount(y&once)+popcount(y&twice)==3) {
            M v=layout.trace(y);
            int i=indexOf[0][v];
            assert(pattern[i]==v);
            key|=Code(1)<<i;
        }
        // One cell per row, whose endpoints can all be avoided.
        for(int j=0;j<3;j++) for(int k=3;k<6;k++) for(int l=6;l<9;l++)
            if(!hit[x[j]][x[k]][x[l]]) key|=Code(1)<<indexOf[1][b(j)|b(k)|b(l)];
        // Same row -> coincidence. Same column -> distance <= 2.
        // All other pairs -> adjacency.
        for(int j=0;j<9;j++) for(int k=0;k<j;k++) {
            bool bad=j/3==k/3 ? x[j]==x[k] :
                     j%3==k%3 ? near[x[j]]&b(x[k]) : g[x[j]]&b(x[k]);
            if(bad) key|=Code(1)<<indexOf[2][b(j)|b(k)];
        }
        auto& bucket=groups[key];
        bucket.layouts.push_back(layout);
        bucket.least=min(bucket.least,n);
        emitted[n]++;
    }
    void run(const string& line) {
        istringstream str(line);
        M m;
        while(str>>m) { assert(n<N); g[n++]=m; }
        assert(n>=3);
        counted[n]++;
        for(int i=0;i<n;i++) {
            if(popcount(g[i])==2) must|=b(i);
            near[i]=g[i];
            EACH(j,g[i]) near[i]|=g[j];
            EACH(j,g[i]&(b(i)-1)) EACH(k,g[i]&g[j]&(b(j)-1)) {
                assert(t<N);
                row[t]=b(i)|b(j)|b(k);
                EACH(v,row[t]) { mates[v]|=row[t]^b(v); occ[v]|=b(t); }
                ++t;
            }
        }
        if(popcount(must)>9) return;
        visit(0,0);
        if(!partition(b(n)-1)) { no_labels[n]++; return; } // 073
        vector<M> triples;
        EACH(x,labels[0]) EACH(y,labels[1]) {
            M f=b(x)|b(y), q=labels[2];
            for(M h:selections) if(!(h&f)) { q&=h; if(!q) break; }
            EACH(z,q) { triples.push_back(f|b(z)); hit[x][y][z]=true; }
        }
        for(unsigned j=0;j<triples.size();j++) for(unsigned k=0;k<=j;k++) {
            M a=triples[j], c=triples[k];
            if(popcount(must&~(a|c))>3) continue;
            for(unsigned l=0;l<=k;l++) {
                M d=triples[l];
                if((a&c&d) || (must&~(a|c|d))) continue;
                if(id<0) {
                    if(!possible()) return;
                    id=graphs.size();
                    graphs.push_back(*this);
                }
                store(a,c,d);
            }
        }
    }
};


struct Count {
    W total=0, square=0, ks=0, survivors=0;
} counts[N+1][N+1];

void join(const Layout& l,const Layout& r,const Flip& f) {
    auto& a=graphs[l.graph];
    auto& d=graphs[r.graph];
    if(a.n>d.n || a.n+d.n>32) return;
    auto& cnt=counts[a.n][d.n];
    cnt.total++;
    W g[32]{};
    int n=a.n+d.n;
    copy_n(a.g,a.n,g);
    for(int j=0;j<d.n;j++) g[j+a.n]=d.g[j]<<a.n;
    for(int k=0;k<9;k++) {
        int i=l.x[f.cell[k]], j=a.n+r.x[k];
        assert(!(g[i]&b(j)));
        g[i]|=b(j);
        g[j]|=b(i);
    }
    for(int j=1;j<n;j++) for(int k=0;k<j;k++)
        if(popcount(g[j]&g[k])>1) { cnt.square++; return; }
    for(int i=0;i<a.n;i++) EACH(j,g[i]&~(b(a.n)-1)) assert(!(g[i]&g[j]));
    for(M u:a.selections) {
        M blocked=l.trace(u);
        for(M v:d.selections) if(!(blocked&f.move(r.trace(v)))) return;
    }
    cnt.ks++;
    cosine::Test z;
    if(z.refuted(n,g,2)) return;
    cnt.survivors++;
    for(int j=0;j<n;j++) cerr<<g[j]<<" ";
    cerr<<"\n";
}

// All left keys disjoint from a given right key are the intersection
// of the sets disjoint in each of twelve bytes.
void match() {
    vector<Code> left;
    vector<const Bucket*> which;
    for(auto& [key,group]:groups) if(group.least<=16) {
        left.push_back(key);
        which.push_back(&group);
    }
    size_t width=(left.size()+63)/64;
    vector<W> table(12*256*width);
    for(unsigned i=0;i<left.size();i++) {
        Code z=left[i];
        for(int j=0;j<12;j++,z>>=8) {
            unsigned mask=255^(z&255);
            for(unsigned k=mask;;k=(k-1)&mask) {
                table[(j*256+k)*width+i/64]|=W(1)<<(i%64);
                if(!k) break;
            }
        }
    }
    cout<<"keys "<<left.size()<<" "<<groups.size()<<endl;
    for(auto& [key,group]:groups) for(auto& f:flips) {
        Code v=f.apply(key), z=v;
        const W* s[12];
        for(int j=0;j<12;j++,z>>=8) s[j]=table.data()+(j*256+(z&255))*width;
        for(unsigned i=0;i<width;i++) {
            W r=s[0][i]&s[1][i]&s[2][i]&s[3][i];
            if(!r) continue;
            r&=s[4][i]&s[5][i]&s[6][i];
            if(!r) continue;
            r&=s[7][i]&s[8][i]&s[9][i]&s[10][i]&s[11][i];
            for(;r;r&=r-1) {
                unsigned k=i*64+countr_zero(r);
                assert(!(v&left[k]));
                for(auto& l:which[k]->layouts) for(auto& d:group.layouts) join(l,d,f);
            }
        }
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    string line;
    while(getline(cin,line)) { Side s; s.run(line); }
    W total=0;
    for(int n=3;n<=N;n++) {
        cout<<"order "<<n<<" "<<counted[n]<<" "<<no_labels[n]<<" "<<emitted[n]<<endl;
        total+=counted[n];
    }
    assert(total==551519);
    match();
    W left=0;
    for(int i=3;i<=N;i++) for(int j=i;j<=N;j++) {
        auto [p,q,r,s]=counts[i][j];
        if(p) cout<<"join "<<i<<" "<<j<<" "<<p<<" "<<q<<" "<<r<<" "<<s<<"\n";
        left+=s;
    }
    return left?1:0;
}
