// 057zzbt. Join reduced graphs for K incoming centres on A.
// Arguments K BFILE. Read the A records on standard input.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <fstream>
#include <map>
#include <unordered_map>
#include <set>
namespace {
using W=uint64_t;
struct Body{int n; array<Mask,17> g;};
struct Row{W pattern; int idx; array<unsigned char,5> pos;};
// Ten pair distances. One side specifies a threshold, the
// other flags all thresholds above its distance to these labels.
W metric(const Mask* G, array<int,5> slots, bool left) {
    W t=0;
    int shift=0;
    for (int i=1; i<5; i++) {
        Mask z=bit(slots[i]), nb[6]; nb[0]=z;
        for (int j=1; j<=4; j++) {
            Mask q=z;
            for (; q; q&=q-1) z|=G[first(q)];
            nb[j]=z;
        }
        for (int j=0; j<i; j++) {
            int threshold=5-(i>=3)-(j>=3);
            int d=0;
            while (d<threshold&&!(nb[d]&bit(slots[j]))) d++;
            if (d<threshold) {
                if (left) t|=W(1)<<(shift+threshold-d-1);
                else t|=W(bit(threshold)-bit(d))<<shift;
            }
            shift+=threshold;
        }
    }
    return t;
}
vector<Body> bodies;
unordered_map<Mask, vector<Row>> groups;
unordered_map<Mask, vector<const vector<Row>*>> fits;
W stats[7]{};
int K, N;
void read(const char* file) {
    ifstream f(file); int m, u, x, y; Mask C, copies, t, d;
    while (f>>m>>u>>C>>x>>y>>copies>>t>>d) {
        Body b{m};
        for (int i=0; i<m; i++) f>>b.g[i];
        assert(f);

        int L[3], k=0;
        for (Mask q=C; q; q&=q-1) L[k++]=first(q);
        int index=bodies.size(); bodies.push_back(b);
        int p[3]={0,1,2};
        do {
            bool ok=true;
            for (int j=K; j<3; j++) if (!(copies&bit(L[p[j]]))) ok=false;
            if (!ok) continue;
            Mask v=0;
            for (Mask q=d; q; q&=q-1) {
                int a=first(q);
                v|=bit((a&24)|((a>>p[0])&1)|(((a>>p[1])&1)<<1)|(((a>>p[2])&1)<<2));
            }
            array<int,5> labels{L[p[0]], L[p[1]], L[p[2]], x, y};
            for (int j=0; j<2; j++) {
                Row row{metric(b.g.data(), labels, false), index};
                copy_n(labels.begin(),5, row.pos.begin());
                groups[v].push_back(row);
                v=(v&0xff0000ffu)|((v&65280)<<8)|((v>>8)&65280);
                swap(labels[3], labels[4]);
            }
        }while (next_permutation(p, p+3));
    }
    assert(f.eof());
    cerr<<"B "<<bodies.size()<<" "<<groups.size()<<"\n";
}
void test(array<int,5> a, const Row& row) {
    auto& b=bodies[row.idx];
    int image[17]; fill_n(image, b.n,-1);
    n=N+K;
    for (int i=0; i<3; i++) image[row.pos[i]]=a[i];
    for (int i=0; i<b.n; i++) if (image[i]<0) {image[i]=n; g[n++]=0;}
    assert(n==N+K+b.n-3&&n<=31);
    for (int i=0; i<b.n; i++) for (Mask q=b.g[i]; q; q&=q-1) g[image[i]]|=bit(image[first(q)]);
    for (int i=3; i<5; i++) {
        int x=a[i], y=image[row.pos[i]];
        if (x==y||g[x]&bit(y)) return;
        g[x]|=bit(y); g[y]|=bit(x);
    }
    for (int i=3; i<5; i++) if (g[a[i]]&g[image[row.pos[i]]]) return;
    ++stats[3];
    for (int i=0; i<n; ++i) for (int j=0; j<i; j++) if (popcount(g[i]&g[j])>1) return;
    ++stats[4];
    if (!paths<31>()) return;
    ++stats[5];
    cosine::Test t;
    if (t.refuted(n, g,8)) return;
    ++stats[6];
    cout<<n<<" "<<K<<" "<<N;for (int i=0;i<n;i++)cout<<" "<<g[i];cout<<endl;
}
void probe() {int m, k, u, x, y; Mask T, v;
    while (cin>>m>>k>>u>>v>>x>>y>>T) {
        N=m; assert(m>=7&&m<=16&&k==K);
        for (int i=0; i<K; i++) cin>>g[N+i];
        for (int i=0; i<N; i++) cin>>g[i];
        assert(cin);
        for (int i=0; i<K; i++) for (Mask q=g[N+i]; q; q&=q-1) g[first(q)]|=bit(N+i);
        // These are exactly the groups with T contained in D.
        auto [it, add]=fits.try_emplace(T);
        if (add) for (auto& [d, Q]:groups) if (!(T&~d)) it->second.push_back(&Q);
        ++stats[0];
        array<int,5> a{N, N+1, N+2, x, y};
        assert(popcount(v)==3-K);
        for (int i=K; i<3; i++) {a[i]=first(v); v&=v-1;}
        W bad=metric(g, a, true);
        Mask old[19]; copy_n(g, N+K, old);
        for (auto q:it->second) {
            stats[1]+=q->size();
            for (auto& row:*q) if (!(bad&row.pattern)) {
                ++stats[2]; test(a, row); copy_n(old, N+K, g);
            }
        }
        if (stats[0]%50000==0) {
            cerr<<"partial "<<fits.size();for (auto r:stats)cerr<<" "<<r;cerr<<" t="<<double(clock())/CLOCKS_PER_SEC<<"\n";
        }
    }
    assert(cin.eof());
    cerr<<"done "<<fits.size();for (auto r:stats)cerr<<" "<<r;cerr<<" t="<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
}
int main(int argc, char**argv) {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    assert(argc==3); K=atoi(argv[1]); read(argv[2]); probe();
}
