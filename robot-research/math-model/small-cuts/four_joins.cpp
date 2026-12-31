// 057zzbj. Join the four-mark sides from four_sides.cpp.
// The unused renamed entry point can give an implicit-return warning.
#define main unused_separation_main
#include "three_separation.cpp"
#undef main
#include <fstream>
#include <unordered_map>

namespace {
int first(unsigned x) { return countr_zero(x); }
constexpr int pairs4[]={3,5,6,9,10,12};  // two-element subsets of four marks
int words[24][16],types[24][65536],pairs[24][64];
int inside[16],legal[64],forbidden[64],between[16][16];

void prepare() {
    // All permutations of marks, sets of words and sets of pairs.
    array<int,4> a{0,1,2,3};
    int j=0;
    do {
        for (int i=1; i<16; i++)
            words[j][i]=words[j][i&(i-1)]|bit(a[first(i)]);
        for (int i=1; i<65536; i++)
            types[j][i]=types[j][i&(i-1)]|bit(words[j][first(i)]);
        for (int i=0; i<64; i++) for (int k=0; k<6; k++) if (i&bit(k)) {
            int v=words[j][pairs4[k]];
            int l=find(begin(pairs4),end(pairs4),v)-begin(pairs4);
            assert(l<6);
            pairs[j][i]|=bit(l);
        }
        ++j;
    } while (next_permutation(a.begin(),a.end()));
    for (int s=0; s<16; s++) for (int k=0; k<6; k++)
        if (!(pairs4[k]&~s)) inside[s]|=bit(k);
    for (int u=0; u<16; u++) for (int v=0; v<16; v++)
        between[u][v]=inside[u|v]&~(inside[u]|inside[v]);

    // For each edge set on the marks, bit 6 flags a triangle or
    // four-cycle, bits 0..5 flag pairs with a marked common neighbour.
    for (int e=0; e<64; e++) {
        int h[4]{};
        for (int k=0; k<6; k++) if (e&bit(k)) {
            int x=first(pairs4[k]), y=first(pairs4[k]^bit(x));
            h[x]|=bit(y);
            h[y]|=bit(x);
        }
        for (int k=0; k<6; k++) {
            int x=first(pairs4[k]), y=first(pairs4[k]^bit(x));
            int z=h[x]&h[y];
            if (z) {
                forbidden[e]|=bit(k);
                if ((e&bit(k)) || popcount(unsigned(z))>=2)
                    forbidden[e]|=64;
            }
        }
        for (int t=0; t<16; t++) if (!(inside[t]&e)) legal[e]|=bit(t);
    }
}

struct Key {
    int m,t,e,h;  // uncovered marks, type, edges, common unmarked neighbours
    int index() const { return m*65536+t; }
    unsigned code() const { return (unsigned(index())<<12)+(e<<6)+h; }
    Key perm(int i) const {
        return {words[i][m],types[i][t],pairs[i][e],pairs[i][h]};
    }
};

struct Side {
    int n;
    array<Mask,18> g;
    Key key;
    array<int,4> marks;
};

struct Group { int e,h; vector<int> items; };
struct Option { const Group* group; int edges; };
vector<Group> groups[16*65536];
unordered_map<unsigned,vector<Option>> cache;
vector<Side> sides;
uint64_t total[4][4]{},joined[4][4]{},passed[4][4]{};

void save(const Side& side) {
    int id=sides.size();
    assert(id<50000000);
    sides.push_back(side);
    for (int j=0; j<24; j++) {
        auto x=side.key.perm(j);
        auto& b=groups[x.index()];
        auto it=find_if(b.begin(),b.end(),[&](const Group& g){
            return g.e==x.e && g.h==x.h;
        });
        if (it==b.end()) {
            b.push_back({x.e,x.h,{}});
            it=b.end()-1;
        }
        it->items.push_back(24*id+j);
    }
}

// X comes from the fixed groups. Y is the current larger side.
const vector<Option>& options(Key y) {
    auto [it,inserted]=cache.try_emplace(y.code());
    auto& ret=it->second;
    if (!inserted) return ret;
    for (int m=0; m<16; m++) {
        if ((m&y.m) || popcount(unsigned(m))>3) continue;
        if (popcount(unsigned(m))>=2 && popcount(unsigned(y.m))>=2) continue;
        int covered=inside[15^m],both=covered&inside[15^y.m];
        int extra=between[m][y.m]&~y.h;
        // A word of X respects Y edges covered on X. A word of
        // both sides would need an extra edge to prevent gluing.
        int allow=legal[y.e&covered]&~(y.t&legal[extra]);
        for (int t=allow; t; t=(t-1)&allow) for (auto& x:groups[65536*m+t]) {
            if ((x.h&y.h) || ((x.e^y.e)&both)) continue;
            if ((x.h&y.e&~x.e) || (y.h&x.e&~y.e)) continue;
            int extra_ok=extra&~x.h;
            for (int f=extra_ok;; f=(f-1)&extra_ok) {
                int e=x.e|y.e|f;
                if (!(forbidden[e]&(64|x.h|y.h)) && !(legal[e]&t&y.t))
                    ret.push_back({&x,e});
                if (!f) break;
            }
        }
    }
    return ret;
}

void attach(const Side& s,int j,int start) {
    int m[18];
    fill_n(m,s.n,-1);
    for (int i=0; i<4; i++) m[s.marks[i]]=first(words[j][bit(i)]);
    for (int i=0; i<s.n; i++) if (m[i]<0) m[i]=start++;
    for (int i=0; i<s.n; i++) for (Mask v=s.g[i]; v; v&=v-1)
        g[m[i]]|=bit(m[first(v)]);
}

void inspect_pair(const Side& x,const Side& y,int p,int e) {
    int a=popcount(unsigned(x.key.m)), b=popcount(unsigned(y.key.m));
    ++total[a][b];
    n=x.n+y.n-4;
    assert(n<=31);
    fill_n(g,n,0);
    attach(x,p,4);
    attach(y,0,x.n);
    for (int k=0; k<6; k++) if (e&bit(k)) {
        int i=first(pairs4[k]),j=first(pairs4[k]^bit(i));
        g[i]|=bit(j);
        g[j]|=bit(i);
    }
    for (int i=0; i<4; i++) if (popcount(g[i])<3) return;
    for (int i=0; i<n; i++) for (int j=0; j<i; j++)
        if (popcount(g[i]&g[j])>1) return;
    ++joined[a][b];
    if (!paths<31>()) return;
    ++passed[a][b];
    for (int i=0; i<n; i++) cout<<g[i]<<" ";
    cout<<"\n";
}

void read(const char* file,int missing,bool small) {
    ifstream in(file);
    assert(in);
    int count;
    Side y{};
    while (in>>y.n>>count) {
        assert(5<=y.n && y.n<=18 && count>0 && missing<=3);
        for (int i=0; i<y.n; i++) in>>y.g[i];
        while (count--) {
            int R,T,L;
            in>>R>>T>>L;
            assert(in && popcount(unsigned(R))==4 && !(R>>y.n));
            assert(T>0 && L<=65535 && !(T&~L));
            if (small && y.n>17) continue;
            int k=0;
            for (int t=R; t; t&=t-1) y.marks[k++]=first(t);
            int h=0,e=0;
            for (int i=0; i<y.n; i++) if (!(R&bit(i))) {
                int p=0;
                for (int j=0; j<4; j++)
                    if (y.g[i]&bit(y.marks[j])) p|=bit(j);
                h|=inside[p];
            }
            for (int j=0; j<6; j++) if (!(L&bit(pairs4[j]))) e|=bit(j);
            assert(legal[e]==L);
            y.key={16-(1<<(4-missing)),T,e,h};
            if (small) save(y);
            else for (auto& opt:options(y.key)) for (int item:opt.group->items) {
                auto& x=sides[item/24];
                if (x.n<=y.n) inspect_pair(x,y,item%24,opt.edges);
            }
        }
    }
    assert(in.eof());
}
} // namespace

int main(int argc,char** argv) {
    assert(argc==5);
    prepare();
    for (int i=1; i<=4; i++) read(argv[i],i-1,true);
    cerr<<"smaller sides "<<sides.size()<<"\n";
    for (int i=1; i<=4; i++) read(argv[i],i-1,false);
    for (int i=0; i<4; i++) for (int j=0; j<4; j++)
        cerr<<i<<" "<<j<<" "<<total[i][j]<<" "<<joined[i][j]<<" "
            <<passed[i][j]<<"\n";
}
