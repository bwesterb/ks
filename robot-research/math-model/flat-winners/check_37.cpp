// With no arguments this checks 026c on python3 -B check_upper.py 37.
// With argument 36 this checks 026f on python3 -B rows_36.py.
// Bits 0..3 are centres, 4+4*i..7+4*i the wings of centre i and
// 20+3*i..22+3*i the loose base i. Wing slots 0,1 and 2,3 are mates.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <string>
using namespace std;

constexpr int C = 15, W = (1<<20)-16;
int bit(int i) { return 1<<i; }
int pop(int s) { return __builtin_popcount(s); }
#define EACH(i,set) for (int tmp_##i=(set), i; tmp_##i && (i=__builtin_ctz(tmp_##i),true); tmp_##i&=tmp_##i-1)
int slot(int i,int p) { return 4+4*i+p; }
int k0(int t) { return t/10+t%10; }  // k excluding the wing's centre mate

struct Graph {
    int a[29] = {};
    void add(int u,int v) { a[u]|=bit(v); a[v]|=bit(u); }
    void del(int u,int v) { a[u]^=bit(v); a[v]^=bit(u); }
    bool possible(int u,int v) const {
        // Forbid any new triangle or square.
        if ((a[u]&bit(v)) || (a[u]&a[v])) return false;
        EACH(w,a[u]) if (a[w]&a[v]) return false;
        return true;
    }
};
Graph B,G;  // B contains only the prescribed bases
int bases[11], type[29], k[29], counts[6];
long long stages[6] = {};
vector<int> answers;
bool extra36=false;
int strict_cores=0,strict_full=0;

// End of the search. Enumerate independent transversals, picking the
// first base not yet met. A shared centre may meet two bases at once.
int colour(int i,int yes,int no) {
    while (i<11 && (yes&bases[i])) i++;
    if (i==11) return 1;
    int total=0;
    EACH(v,bases[i]&~no) total+=colour(i+1,yes|bit(v),no|G.a[v]);
    return total;
}
int cycle_root(int nbase) {
    // At root v, each base touching v but not containing it contributes
    // a pair with complementary squared overlaps. Whenever x,y are
    // adjacent endpoints outside a pair, p(x)<p(mate(y)).
    int limit=nbase==8?20:29;
    for (int v=0;v<limit;v++) {
        int todo=0, mate[29];
        for (int b=0;b<nbase;b++) {
            int z=bases[b];
            if (z&bit(v)) continue;
            int touched=z&G.a[v];
            if (!touched) continue;
            int pair=z^touched;
            assert(!(todo&pair) && pop(pair)==2);
            EACH(i,pair) mate[i]=pair^bit(i);
            todo|=pair;
        }
        if (pop(todo)<6) continue;
        int all=todo;
        while (todo) {
            int next=0;
            EACH(x,todo) {
                EACH(y,G.a[x]&all&~mate[x]) if (mate[y]&todo) {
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
void finish() {
    int degree=0;
    for (int i=0;i<29;i++) {
        degree+=pop(G.a[i]);
        for (int j=0;j<i;j++) assert(pop(G.a[i]&G.a[j])<=1);
    }
    assert(degree==(extra36?138:140));
    int n=colour(0,0,0);
    answers.push_back(n);
    if (extra36) {
        if (n) return;
        if (cycle_root(11)>=0) { strict_full++; return; }
    }
    cout<<"colourings "<<n<<"\nadjacency";
    for (int a:G.a) cout<<' '<<a;
    cout<<endl;
    assert(n>0);
}

// A loose pattern fixes LL edges and all nine loose types. A loose
// vertex u has need[u] core neighbours, of which nc[u] are centres.
// ll[u] stores its loose neighbours, away[u] the bases they belong to.
struct Pattern {
    int ll[9]={}, away[9]={}, need[9], nc[9], kval[9];
};
unordered_map<int,vector<Pattern>> patterns;
int key(const int sizes[3],const int nc[3]) {
    // At most 3*5 core contacts and 3*2 centre contacts per base.
    int h=0;
    for (int i=0;i<3;i++) h=h*128+sizes[i]*8+nc[i];
    return h;
}
void prepare_loose() {
    patterns.clear();
    for (int pairs=0;pairs<8;pairs++) if (pop(pairs)==counts[5]) {
        // A loose base with two LL edges can use one ray twice or two
        // different rays. The first edge uses slot 0 by symmetry.
        int d[3]={},e=0;
        for (int i=0;i<3;i++) for (int j=i+1;j<3;j++,e++)
            if (pairs&bit(e)) { d[i]++; d[j]++; }
        for (int split=0;split<8;split++) {
            bool ok=true;
            EACH(i,split) if (d[i]<2) ok=false;
            if (!ok) continue;
            Graph T=B;
            Pattern p;
            int seen[3]={};
            e=0;
            for (int i=0;i<3;i++) for (int j=i+1;j<3;j++,e++) if (pairs&bit(e)) {
                int u=3*i+(seen[i]++ && (split&bit(i)));
                int v=3*j+(seen[j]++ && (split&bit(j)));
                if (!T.possible(20+u,20+v)) ok=false;
                T.add(20+u,20+v);
                p.ll[u]|=bit(v); p.ll[v]|=bit(u);
                p.away[u]|=bit(j); p.away[v]|=bit(i);
            }
            if (!ok) continue;
            int t[9];
            copy(type+20,type+29,t);
            assert(is_sorted(t,t+9));
            do {
                int sizes[3]={},nc[3]={};
                ok=true;
                for (int u=0;u<9;u++) {
                    p.kval[u]=k0(t[u]);
                    p.nc[u]=t[u]%10;
                    p.need[u]=t[u]/10-pop(p.ll[u]);
                    if (p.need[u]<p.nc[u]) ok=false;
                    // Slots unused by LL are interchangeable.
                    if (u%3 && !p.ll[u-1] && !p.ll[u] && t[u]<t[u-1]) ok=false;
                    sizes[u/3]+=p.need[u];
                    nc[u/3]+=p.nc[u];
                }
                for (int u=0;u<9;u++) EACH(v,p.ll[u])
                    if (p.kval[u]+p.kval[v]>7) ok=false;
                if (ok) patterns[key(sizes,nc)].push_back(p);
            } while (next_permutation(t,t+9));
        }
    }
}

int columns[3],remaining[3],allowed[9],order9[9];
void attach(const Pattern &p,int at) {
    if (at==9) {
        for (int r:remaining) assert(!r);
        finish();
        return;
    }
    int u=order9[at], b=u/3;
    int available=allowed[u]&remaining[b];
    if (!p.need[u]) return attach(p,at+1);
    for (int x=available;x;x=(x-1)&available) {
        if (pop(x)!=p.need[u] || pop(x&C)!=p.nc[u]) continue;
        int added=0;
        EACH(j,x) {
            if (!G.possible(20+u,j)) break;
            G.add(20+u,j); added|=bit(j);
        }
        if (added==x) {
            remaining[b]^=x;
            attach(p,at+1);
            remaining[b]^=x;
        }
        EACH(j,added) G.del(20+u,j);
    }
}
void cover() {
    stages[5]++;
    int sizes[3],nc[3];
    for (int b=0;b<3;b++) { sizes[b]=pop(columns[b]); nc[b]=pop(columns[b]&C); }
    auto it=patterns.find(key(sizes,nc));
    if (it==patterns.end()) return;
    int good[6]={};
    for (int x=0;x<20;x++) for (int t=1;t<=5 && k[x]+t<=7;t++) good[t]|=bit(x);
    for (const Pattern &p:it->second) {
        bool ok=true;
        int reach[3]={};
        for (int u=0;u<9;u++) {
            int v=columns[u/3]&good[p.kval[u]];
            // If u has a neighbour in loose base j, u cannot meet a
            // core ray touching j. That would make a triangle or square.
            EACH(j,p.away[u]) v&=~columns[j];
            if (pop(v&C)<p.nc[u] || pop(v&W)<p.need[u]-p.nc[u]) { ok=false; break; }
            allowed[u]=v;
            reach[u/3]|=v;
            if (u%3==2 && reach[u/3]!=columns[u/3]) { ok=false; break; }
        }
        if (!ok) continue;
        for (int u=0;u<9;u++) { G.a[u+20]|=p.ll[u]<<20; order9[u]=u; }
        sort(order9,order9+9,[&](int i,int j) {
            return pop(allowed[i])-p.need[i] < pop(allowed[j])-p.need[j];
        });
        copy(columns,columns+3,remaining);
        attach(p,0);
        for (int u=0;u<9;u++) G.a[u+20]^=p.ll[u]<<20;
    }
}

// Which loose bases does each core vertex meet? Adjacent vertices
// must choose disjoint subsets, and residual[x] is prescribed.
int residual[20],membership[20],order20[20];
void choose(int i,int n,int separated) {
    if (i==n) return cover();
    int x=order20[i], available=7;
    EACH(v,G.a[x]) available&=~membership[v];
    for (int s=available;s;s=(s-1)&available) {
        if (pop(s)!=residual[x]) continue;
        // Order the three columns lexicographically in this row order.
        if (!(separated&1) && (s&1)<((s>>1)&1)) continue;
        if (!(separated&2) && (s&2)<((s>>1)&2)) continue;
        membership[x]=s;
        EACH(j,s) columns[j]|=bit(x);
        choose(i+1,n,separated|((s^(s>>1))&3));
        EACH(j,s) columns[j]^=bit(x);
        membership[x]=0;
    }
}
bool cycle_tested;
int core_root;
void distribute() {
    // Strict order depends only on the untyped core, so test once when
    // we first find an admissible assignment of its wing types.
    if (extra36) {
        if (!cycle_tested) {
            core_root=cycle_root(8);
            cycle_tested=true;
            if (core_root>=0) strict_cores++;
        }
        if (core_root>=0) return;
    }
    stages[4]++;
    int n=0;
    for (int i=0;i<20;i++) if (residual[i]) {
        EACH(j,G.a[i]) if (residual[i]+residual[j]>3) return;
        order20[n++]=i;
    }
    sort(order20,order20+n,[](int a,int b) { return residual[a]>residual[b]; });
    choose(0,n,0);
}

// At this point all extra core edges are present. Assign the prescribed
// wing types using the number q of CW edges and the number ww of WW.
// Lower k bounds by number of incoming arrows and WW contacts so far.
int lowk[4][4], min_k[20];
int freq[50], q[20], ww[20], order16[16];
void wing_types(int v) {
    if (v==16) return distribute();
    int z=order16[v], i=z/4-1, lo=q[z]+ww[z];
    for (int m=lo;m<=4 && m-lo<=3-residual[i];m++) {
        int t=10*m+q[z];
        if (!freq[t]) continue;
        int kz=1+m+q[z];
        bool ok=true;
        EACH(j,G.a[z]&~B.a[z]) if (k[j] && k[j]+kz>7) ok=false;
        if (!ok) continue;
        if (k[z^1] && m-lo+residual[z^1]>3-residual[i]) continue;
        k[z]=kz; residual[z]=m-lo; freq[t]--;
        wing_types(v+1);
        freq[t]++; k[z]=0;
    }
}

// Matrix bit 4*x+y is a WW connection from slot x to slot y.
// Fix each slot already used by an earlier contact. Keep one matrix
// per orbit under all remaining permutations preserving wing pairs.
struct Matching { int n=0,x[3]={},y[3]={}; };
vector<Matching> matchings[16][16][4];
void prepare_wings() {
    vector<array<int,4>> sym;
    array<int,4> p={0,1,2,3};
    do {
        if ((p[0]^p[1])==1) sym.push_back(p);
    } while (next_permutation(p.begin(),p.end()));
    for (int e=0;e<65536;e++) {
        int n=pop(e);
        if (n>3) continue;
        int rows=0,cols=0,pairs=0;
        Matching m;
        EACH(z,e) {
            int x=z/4,y=z%4;
            rows|=bit(x); cols|=bit(y); pairs|=bit(2*(x/2)+y/2);
            m.x[m.n]=x; m.y[m.n++]=y;
        }
        if (pop(rows)!=n || pop(cols)!=n || pop(pairs)!=n) continue;
        for (int a=0;a<16;a++) for (int b=0;b<16;b++) {
            bool keep=true;
            for (auto s:sym) for (auto t:sym) {
                bool fixes=true;
                EACH(x,a) if (s[x]!=x) fixes=false;
                EACH(y,b) if (t[y]!=y) fixes=false;
                if (!fixes) continue;
                int f=0;
                EACH(z,e) f|=bit(4*s[z/4]+t[z%4]);
                if (f<e) keep=false;
            }
            if (keep) matchings[a][b][n].push_back(m);
        }
    }
}

constexpr int pairs4[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
int used[4], per_pair[6], cap[6], arcs[4];
// Each finished wing pair and its centre together have at most three
// contacts on loose bases. Use lower k bounds before assigning wing types.
bool enough_space(int i) {
    for (int p=0;p<4;p+=2) {
        int x=slot(i,p),y=x+1;
        int rx=min_k[x]-1-2*q[x]-ww[x];
        int ry=min_k[y]-1-2*q[y]-ww[y];
        if (rx+ry+residual[i]>3) return false;
    }
    return true;
}
void wing_edges(int at) {
    // With pairs4 in lexicographic order, the last partner of bow-tie 0
    // has just been processed at index 3, that of 1 at 5, and 2,3 at 6.
    if (extra36) {
        if (at==3 && !enough_space(0)) return;
        if (at==5 && !enough_space(1)) return;
        if (at==6 && (!enough_space(2) || !enough_space(3))) return;
    }
    if (at==6) {
        stages[3]++;
        cycle_tested=false;
        int n=0;
        for (int p=2;p>=0;p--) for (int z=4;z<20;z++)
            if (min(2,q[z]+ww[z])==p) order16[n++]=z;
        return wing_types(0);
    }
    int i=pairs4[at][0],j=pairs4[at][1];
    if (!per_pair[at]) return wing_edges(at+1);
    int a=used[i],b=used[j];
    for (const Matching &m:matchings[a][b][per_pair[at]]) {
        int n=0;
        for (;n<m.n;n++) {
            int x=slot(i,m.x[n]),y=slot(j,m.y[n]);
            // Including this edge, k(x) >= 2+ww[x]+2*q[x].
            if (4+ww[x]+ww[y]+2*(q[x]+q[y])>7 || !G.possible(x,y)) break;
            if (extra36) {
                int kx=lowk[q[x]][ww[x]+1],ky=lowk[q[y]][ww[y]+1];
                if (kx+ky>7) break;
                bool ok=true;
                if (kx>min_k[x]) EACH(v,G.a[x]&~B.a[x]) if (kx+min_k[v]>7) ok=false;
                if (ky>min_k[y]) EACH(v,G.a[y]&~B.a[y]) if (ky+min_k[v]>7) ok=false;
                if (!ok) break;
                min_k[x]=kx; min_k[y]=ky;
            }
            G.add(x,y); ww[x]++; ww[y]++;
            used[i]|=bit(m.x[n]); used[j]|=bit(m.y[n]);
        }
        if (n==m.n) wing_edges(at+1);
        while (n) {
            n--;
            int x=slot(i,m.x[n]),y=slot(j,m.y[n]);
            G.del(x,y); ww[x]--; ww[y]--;
            min_k[x]=lowk[q[x]][ww[x]]; min_k[y]=lowk[q[y]][ww[y]];
        }
        used[i]=a; used[j]=b;
    }
}
void targets(int at) {
    if (at==6) {
        int histogram[5]={};
        for (int z=4;z<20;z++) histogram[q[z]]++;
        for (int z=4;z<20;z++) histogram[type[z]%10]--;
        for (int x:histogram) if (x) return;
        for (int z=0;z<20;z++) min_k[z]=z<4?k[z]:lowk[q[z]][0];
        stages[2]++;
        return wing_edges(0);
    }
    int i=pairs4[at][0],j=pairs4[at][1];
    if (arcs[j]&bit(i)) swap(i,j);
    if (!(arcs[i]&bit(j))) return targets(at+1);
    int before=used[j];
    for (int p=0;p<4;p++) {
        // Use the first slot of a pair first, and the first pair first.
        if ((p&1) && !(before&bit(p-1))) continue;
        if (p>=2 && !(before&3)) continue;
        int x=slot(j,p);
        if (!G.possible(i,x)) continue;
        G.add(i,x); used[j]|=bit(p); q[x]++;
        targets(at+1);
        used[j]=before; q[x]--; G.del(i,x);
    }
}

// Canonicalize only the CC, CW direction and WW count on each pair.
// This is done before any wing is distinguished.
bool canonical() {
    int a[4][4]={};
    for (int e=0;e<6;e++) {
        int i=pairs4[e][0],j=pairs4[e][1];
        a[i][j]=(G.a[i]&bit(j)?4 : arcs[i]&bit(j)?8 : arcs[j]&bit(i)?12 : 0)+per_pair[e];
        a[j][i]=(G.a[j]&bit(i)?4 : arcs[j]&bit(i)?8 : arcs[i]&bit(j)?12 : 0)+per_pair[e];
    }
    array<int,4> p={0,1,2,3};
    while (next_permutation(p.begin(),p.end())) {
        bool same=true;
        for (int i=0;i<4;i++) if (type[p[i]]!=type[i]) same=false;
        if (!same) continue;
        for (auto &pair:pairs4) {
            int i=pair[0],j=pair[1];
            if (a[i][j]<a[p[i]][p[j]]) break;
            if (a[i][j]>a[p[i]][p[j]]) return false;
        }
    }
    return true;
}
void allocate_ww(int at,int num) {
    if (at==6) {
        if (num) return;
        if (extra36) {
            // Sum the four smallest wing degrees. In any bow-tie its
            // wings need at least this many incident edges in total.
            int inc[4]={},minsum=0;
            for (int e=0;e<6;e++) {
                int i=pairs4[e][0],j=pairs4[e][1];
                inc[i]+=per_pair[e]+((arcs[j]>>i)&1);
                inc[j]+=per_pair[e]+((arcs[i]>>j)&1);
            }
            for (int z=4;z<8;z++) minsum+=type[z]/10;
            for (int i=0;i<4;i++) if (inc[i]+6-2*residual[i]<minsum) return;
        }
        if (!canonical()) return;
        stages[1]++;
        return targets(0);
    }
    int more=0;
    for (int e=at+1;e<6;e++) more+=cap[e];
    for (int d=max(0,num-more);d<=min(num,cap[at]);d++) {
        per_pair[at]=d;
        allocate_ww(at+1,num-d);
    }
}
void arrows(int at,int num) {
    if (at==6) {
        if (num) return;
        for (int i=0;i<4;i++) {
            residual[i]=type[i]/10-type[i]%10-pop(arcs[i]);
            if (residual[i]<0 || residual[i]>3) return;
        }
        return allocate_ww(0,counts[3]);
    }
    int i=pairs4[at][0],j=pairs4[at][1];
    if (G.a[i]&bit(j)) { cap[at]=0; return arrows(at+1,num); }
    cap[at]=3; arrows(at+1,num);
    if (num>0) {
        cap[at]=2;
        arcs[i]|=bit(j); arrows(at+1,num-1); arcs[i]^=bit(j);
        arcs[j]|=bit(i); arrows(at+1,num-1); arcs[j]^=bit(i);
    }
}
void row() {
    stages[0]++;
    prepare_loose();
    for (int i=0;i<4;i++) k[i]=k0(type[i]);
    fill(freq,freq+50,0);
    for (int i=4;i<20;i++) freq[type[i]]++;
    assert(is_sorted(type+4,type+20));
    for (int c=0;c<=3;c++) for (int d=0;d<=3;d++) {
        lowk[c][d]=10;
        for (int m=c+d;m<=4;m++) if (freq[10*m+c]) { lowk[c][d]=1+m+c; break; }
    }
    for (int mask=0;mask<64;mask++) if (pop(mask)==counts[0]) {
        G=B;
        bool ok=true;
        EACH(e,mask) {
            int i=pairs4[e][0],j=pairs4[e][1];
            if (k[i]+k[j]>7 || !G.possible(i,j)) { ok=false; break; }
            G.add(i,j);
        }
        for (int i=0;i<4;i++) if (pop(G.a[i]&C)!=type[i]%10) ok=false;
        if (ok) arrows(0,counts[1]);
    }
}
int main(int argc,char **argv) {
#ifdef NDEBUG
    cerr<<"Enable assertions to run this checker.\n";
    return 2;
#endif
    assert(argc==1 || (argc==2 && string(argv[1])=="36"));
    extra36=argc==2;
    prepare_wings();
    for (int i=0;i<8;i++) bases[i]=bit(i/2)|(3<<(4+2*i));
    for (int i=0;i<3;i++) bases[i+8]=7<<(20+3*i);
    for (int b:bases) EACH(i,b) B.a[i]|=b^bit(i);
    while (cin>>type[0]) {
        for (int i=1;i<29;i++) cin>>type[i];
        for (int &a:counts) cin>>a;
        assert(cin);
        for (int i=0;i<29;i++) {
            assert(type[i]>=10 && type[i]%10<=type[i]/10);
            assert(k0(type[i])<=(i<20?4:5));
        }
        row();
        if (extra36 && stages[0]%100==0) cerr<<stages[0]<<" rows processed"<<endl;
    }
    cout<<"stages";
    for (auto n:stages) cout<<' '<<n;
    cout<<endl;
    sort(answers.begin(),answers.end());
    if (extra36) {
        cout<<"strict cores "<<strict_cores<<", full graphs "<<answers.size()
            <<", strict uncolourable graphs "<<strict_full<<endl;
        assert(stages[0]==1428);
    } else {
        assert(stages[0]==732 && answers==vector<int>({4,5}));
    }
}
