// 057zzbs. One crossing basis and six further crossing edges.
// Read a covered-graph file through order 17 and a witness file
// from single_witness.py. The marks are the copied ray p and
// the six endpoints of the extras in a prescribed order.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <fstream>
#include <map>

namespace {
using W=uint64_t;
W downsets[64],upsets[64];
W wb(int i) { return W(1)<<i; }

struct Type {
    W zero,one;
    auto operator<=>(const Type&) const=default;
};

// Data needed to test distances on the two sides before building
// the union. A distance of at least four is stored as four.
struct Profile {
    int graph,center;
    array<int,6> ends;
    Mask equal=0,close=0,edge=0;
    int dist[6];
    void init() {
        Mask p=bit(center);
        for (int i=0; i<6; ++i) {
            Mask hit=bit(ends[i]);
            int t=0;
            while (!(hit&p) && t<4) {
                Mask d=0;
                for (Mask q=hit; q; q&=q-1) d|=g[first(q)];
                hit|=d;
                ++t;
            }
            dist[i]=t;
            for (int j=0; j<i; ++j) {
                int u=ends[i],v=ends[j],b=i*(i-1)/2+j;
                if (u==v) equal|=bit(b);
                if (u==v || (g[u]&g[v]) || (g[u]&bit(v))) close|=bit(b);
                if (g[u]&bit(v)) edge|=bit(b);
            }
        }
    }
};

struct Saved { array<Mask,17> g; int n; };
struct Group {
    vector<Profile> rows[2];
    W zero=0,one=0;
};
map<Type,Group> keys[4];
map<Type,vector<Group*>> table[4];
vector<Saved> saved;
W stat[18][18][6]{};
int current=-1;

// At fixed spare cell (row h, column k), group right-side
// records by the two antichains of minimal supports.
void keep(Type t,int h,int k,Profile a) {
    auto& group=keys[2*h+k][t];
    a.init();
    if (current==-1) {
        current=saved.size();
        saved.push_back({{},n});
        copy_n(g,n,saved.back().g.begin());
    }
    a.graph=current;
    group.rows[n==17].push_back(a);
}

void prepare() {
    // All supports disjoint from some right support.
    for (int i=0; i<4; ++i) for (auto& [t,k]:keys[i]) {
        for (W q=t.zero; q; q&=q-1) k.zero|=downsets[63-countr_zero(q)];
        for (W q=t.one; q; q&=q-1) k.one|=downsets[63-countr_zero(q)];
    }
}

void joinrow(const Profile& a,const Profile& b) {
    int N=n;
    auto& body=saved[b.graph];
    auto& f=stat[N][body.n];
    ++f[1];
    assert(n+body.n<=32);
    Mask old[16];
    copy_n(g,N,old);
    int ids[17];
    for (int i=0; i<body.n; ++i) {
        if (i==b.center) ids[i]=a.center;
        else {
            ids[i]=n;
            g[n++]=0;
        }
    }
    for (int i=0; i<body.n; ++i)
        for (Mask q=body.g[i]; q; q&=q-1)
            g[ids[i]]|=bit(ids[first(q)]);
    for (int i=0; i<6; ++i) {
        int x=a.ends[i],y=ids[b.ends[i]];
        g[x]|=bit(y);
        g[y]|=bit(x);
    }
    auto test=[&] {
        for (int i=0; i<6; ++i) if (g[a.ends[i]]&g[ids[b.ends[i]]]) return;
        ++f[2];
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j)
            if (popcount(g[i]&g[j])>1) return;
        ++f[3];
        if (!paths<31>()) return;
        ++f[4];
        cerr<<"signed "<<N<<" "<<a.center;
        for (int i=0; i<n; ++i) cerr<<" "<<g[i];
        cerr<<"\n";
        // A direct cross-check on any graph reaching the interval test.
        auto saved_bases=bases,saved_colours=colourings;
        bases.clear();
        colourings.clear();
        for (int i=1; i<n; ++i) for (Mask q=g[i]&(bit(i)-1); q; q&=q-1) {
            int j=first(q);
            Mask z=g[i]&g[j]&(bit(j)-1);
            if (z) bases.push_back(bit(i)|bit(j)|z);
        }
        visit(0,0);
        assert(colourings.empty());
        bases=move(saved_bases);
        colourings=move(saved_colours);
        cosine::Test t;
        if (t.refuted(n,g,8)) return;
        ++f[5];
        cout<<n<<" "<<a.center<<" "<<N;
        for (int i=0; i<n; ++i) cout<<" "<<g[i];
        cout<<endl;
    };
    test();
    n=N;
    copy_n(old,n,g);
}

void meet(Type t,int h,int k,Profile a) {
    int q=2*h+k;
    auto [it,fresh]=table[q].try_emplace(t);
    if (fresh) for (auto& [key,group]:keys[q])
        if (!(t.zero&group.zero) && !(t.one&group.one))
            it->second.push_back(&group);
    if (it->second.empty()) return;
    a.init();
    for (auto* gr:it->second) for (int j=0; j<=int(n<16); ++j)
        for (const auto& b:gr->rows[j]) {
            auto& f=stat[n][saved[b.graph].n];
            ++f[0];
            if ((a.edge&b.edge) || (a.equal&b.close) || (a.close&b.equal))
                continue;
            bool ok=true;
            for (int i=0; i<6; ++i) if (a.dist[i]+b.dist[i]<4) ok=false;
            if (ok) joinrow(a,b);
        }
}

// For the left side use the local left labels as rows. For the
// right side work in transposed coordinates until entry().
struct Options {
    int a,b,z;
    Mask used;
};
struct Search {
    bool right;
    W count[18][4]{};
    Mask lab[3],must,p;
    vector<Options> cols[3];
    vector<Mask> sets[2];

    bool proper() {
        for (Mask a:colourings) if (a&1) for (Mask b:colourings) if (!(a&b)) {
            Mask c=all^(a|b);
            bool ok=true;
            for (Mask q=c; q; q&=q-1) if (g[first(q)]&c) ok=false;
            if (!ok) continue;
            lab[0]=a;
            lab[1]=b;
            lab[2]=c;
            return true;
        }
        return false;
    }

    // Column q must hit every local selection with bit [q=0] at p.
    // The column uses row r, optionally row s and optionally a spare.
    // Bit 17 is a sentinel outside the graph.
    void options(int q,int r,int s,int spare) {
        cols[q].clear();
        for (Mask a=lab[r]; a; a&=a-1)
            for (Mask b=s<0?bit(17):lab[s]; b; b&=b-1) {
                Mask z=bit(first(a))|(s<0?0:bit(first(b)));
                Mask todo=spare<0?bit(17):lab[spare];
                for (Mask u:sets[q==0]) if (!(z&u)) {
                    todo&=u;
                    if (!todo) break;
                }
                for (Mask j=todo; j; j&=j-1) {
                    Mask t=z|(spare<0?0:bit(first(j)));
                    cols[q].push_back({first(a),first(b),first(j),t});
                }
            }
    }

    void entry(Options a,Options b,Options c,int h,int k) {
        Profile row{-1,first(p),{a.a,b.a,c.a,b.b,c.b,k==0?a.z:b.z}};
        if (right) swap(row.ends[2],row.ends[3]);
        W ts[2]{};
        for (int r=0; r<2; ++r) for (Mask s:sets[r]) {
            int v=0;
            for (int i=0; i<6; ++i) v|=((s>>row.ends[i])&1)<<i;
            if (downsets[v]&ts[r]) continue;
            Mask hit=s&(a.used|b.used|c.used);
            if (!r && popcount(hit)==1 && (g[first(p)]&hit)) return;
            if (r && !(hit&~p)) return;
            ts[r]=(ts[r]&~upsets[v])|wb(v);
        }
        ++count[n][3];
        if (right) keep({ts[0],ts[1]},k,h,row);
        else meet({ts[0],ts[1]},h,k,row);
    }

    void arrays(int h,int k) {
        options(0,0,-1,k==0?h:-1);
        if (cols[0].empty()) return;
        options(1,1,2,k==1?h:-1);
        if (cols[1].empty()) return;
        if (k==0) cols[2]=cols[1];
        else options(2,1,2,-1);
        if (cols[2].empty()) return;
        for (auto a:cols[0]) for (auto b:cols[1]) {
            Mask left=must&~(a.used|b.used);
            if (popcount(left)>2) continue;
            for (auto c:cols[2]) if (!(left&~c.used)) {
                ++count[n][2];
                entry(a,b,c,h,k);
            }
        }
    }

    void solve(Mask witness=0) {
        current=-1;
        auto& f=count[n];
        ++f[0];
        all=bit(n)-1;
        low=0;
        for (int i=0; i<n; ++i) if (popcount(g[i])==2) low|=bit(i);
        if (popcount(low)>7 || (right && !low)) return;
        bases.clear();
        colourings.clear();
        for (int i=1; i<n; ++i) for (Mask q=g[i]&(bit(i)-1); q; q&=q-1) {
            int j=first(q);
            Mask z=g[i]&g[j]&(bit(j)-1);
            if (z) bases.push_back(bit(i)|bit(j)|z);
        }
        visit(0,0);
        if (!witness && !proper()) return;
        if (!paths<17>()) return;
        ++f[1];
        Mask colors[3];
        copy_n(lab,3,colors);
        Mask avail=witness?witness:((right || popcount(low)>6)?low:all);
        for (; avail; avail&=avail-1) {
            p=bit(first(avail));
            must=low&~p;
            copy_n(colors,3,lab);
            for (int i=0; i<3; ++i) if (lab[i]&p) {
                swap(lab[i],lab[0]);
                break;
            }
            if (right) lab[0]^=p;
            sets[0].clear();
            sets[1].clear();
            for (Mask h:colourings) sets[!!(h&p)].push_back(h);
            for (int h=0; h<2; ++h) for (int k=0; k<2; ++k) {
                arrays(h,k);
                if (h==1) {
                    swap(lab[1],lab[2]);
                    arrays(h,k);
                    swap(lab[1],lab[2]);
                }
            }
        }
    }

    void pass(const char* file,const char* witnesses) {
        FILE* input=fopen(file,"r");
        assert(input);
        fill_n(seen,19,0);
        char s[4096];
        while (fgets(s,sizeof s,input)) {
            n=0;
            for (char* p=s; *p;) {
                if (*p<=32) { ++p; continue; }
                assert(n<17 && *p>='0' && *p<='9');
                g[n++]=strtoul(p,&p,10);
            }
            if (n) {
                ++seen[n];
                if (n<=16+int(right)) solve();
            }
        }
        assert(feof(input));
        fclose(input);
        uint64_t expected[18]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,
                              7176,54227,488458,5231704};
        for (int i=3; i<=17; ++i) assert(seen[i]==expected[i]);
        if (right) {
            n=17;
            ifstream f(witnesses);
            Mask p;
            int extra=0;
            while (f>>p) {
                for (Mask& u:lab) f>>u;
                for (int i=0; i<n; ++i) f>>g[i];
                assert(f && p);
                solve(p);
                ++extra;
            }
            assert(f.eof() && extra==1);
        }
        for (int i=3; i<18; ++i) if (count[i][0]) {
            cerr<<(right?"B ":"A ")<<i;
            for (W v:count[i]) cerr<<" "<<v;
            cerr<<"\n";
        }
    }
};
} // namespace

int main(int argc,char** argv) {
    assert(argc==3);
    for (int i=0; i<64; ++i) for (int j=0; j<64; ++j) if (!(i&~j)) {
        downsets[j]|=wb(i);
        upsets[i]|=wb(j);
    }
    Search b{true};
    b.pass(argv[1],argv[2]);
    prepare();
    Search a{false};
    a.pass(argv[1],argv[2]);
    for (int i=3; i<17; ++i) for (int j=3; j<18; ++j) if (stat[i][j][0]) {
        cerr<<"join "<<i<<" "<<j;
        for (auto v:stat[i][j]) cerr<<" "<<v;
        cerr<<"\n";
    }
}
