// 041h, the case of one additional perpendicular pair between shared rays.
// Input is a stream of connected subcubic base graphs in short graph6 format.
// The proof in the note explains the filters and the two final checks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include "../squared_intervals.hpp"

using namespace std;
using cosine::Mask;
using cosine::bit;
int pop(Mask m) { return __builtin_popcount(m); }
int first(Mask m) { return __builtin_ctz(m); }
#define EACH(i,m) for (Mask t_##i=(m), i; t_##i && (i=first(t_##i),true); t_##i&=t_##i-1)

string line;
Mask h,g;
[[noreturn]] void fail(const char* msg) {
    cerr<<msg<<" in "<<line<<" with endpoints "<<h<<' '<<g<<endl;
    exit(1);
}
long long inputs, tests, valid, outer, immediate, residual;
long long at_start, easy_cases, search_nodes, four_cases, four_leaves;

// Matching computations on bases. An edge is represented by its two bits.
int v, rays;
Mask all, adj[20];
void flip(Mask e) {
    EACH(i,e) adj[i]^=e^bit(i);
}
Mask close_to(Mask m) {
    Mask b=m;
    EACH(i,m) b|=adj[i];
    return b;
}
bool perfect(Mask m,vector<Mask>* result=nullptr) {
    if (!m) return true;
    int a=-1, best=4;
    EACH(i,m) {
        int d=pop(adj[i]&m);
        if (!d) return false;
        if (d<best) { best=d; a=i; if (d==1) break; }
    }
    EACH(j,adj[a]&m) {
        Mask e=bit(a)|bit(j);
        if (perfect(m^e,result)) {
            if (result) result->push_back(e);
            return true;
        }
    }
    return false;
}
bool omitting(Mask e,Mask m) {
    flip(e);
    bool ok=perfect(m);
    flip(e);
    return ok;
}
Mask exposed(Mask e) {
    // Deleting this mandatory edge leaves deficiency two.
    flip(e);
    Mask b=e;
    EACH(i,all^e) if (!(b&bit(i))) {
        EACH(j,all^bit(i)) if (perfect(all^bit(i)^bit(j))) {
            b|=bit(i)|bit(j);
            break;
        }
    }
    flip(e);
    return b;
}
vector<Mask> open_pairs;
int compatible() {
    // Lower bound on compatible private pairs from their incident bases.
    int result=0;
    open_pairs.clear();
    EACH(i,all) if (pop(adj[i])<3) {
        EACH(j,bit(i)-1) if (pop(adj[j])<3) {
            Mask pair=bit(i)|bit(j);
            if (!omitting(h,all^pair) && !omitting(g,all^pair)) continue;
            open_pairs.push_back(pair);
            int k=(3-pop(adj[i]))*(3-pop(adj[j]));
            bool safe=(adj[i]&(bit(j)|adj[j])) || ((pair&h)&&(pair&g));
            result+=k-!safe;
        }
    }
    return result;
}

// Graph on rays. The only required cross-edge in C initially is h-g.
using Graph=array<Mask,31>;
int n;
Graph graph;
cosine::Test tester;
vector<Mask> clauses;
void clique(Mask m) {
    EACH(i,m) graph[i]|=m^bit(i);
}
void base(int a,int b,int c) { clique(bit(a)|bit(b)|bit(c)); }
bool square() {
    for (int i=1;i<n;i++) for (int j=0;j<i;j++)
        if (pop(graph[i]&graph[j])>1) return true;
    return false;
}
void core() {
    Mask slots[20]={}, priv[20]={}, extra=0;
    n=0;
    graph.fill(0);
    EACH(i,all) EACH(j,adj[i]&(bit(i)-1)) {
        Mask r=bit(n++), e=bit(i)|bit(j);
        slots[i]|=r;
        slots[j]|=r;
        if (e==h || e==g) extra|=r;
    }
    assert(pop(extra)==2);
    clique(extra);
    EACH(i,all) {
        while (pop(slots[i])<3) {
            Mask r=bit(n++);
            slots[i]|=r;
            priv[i]|=r;
        }
        clique(slots[i]);
    }
    assert(n==rays);
    clauses.clear();
    for (Mask p:open_pairs) {
        int i=first(p), j=first(p^bit(i));
        EACH(a,priv[i]) EACH(b,priv[j]) clauses.push_back(bit(a)|bit(b));
    }
}
void multiply(Mask choices) {
    vector<Mask> next;
    for (Mask c:clauses) EACH(i,choices) next.push_back(c|bit(i));
    clauses.swap(next);
}
void add_remainder(int d,int s) {
    // d=-7 indicates the theta graph of path lengths 2,3,3.
    int c=n;
    if (d==-7) {
        n+=13;
        base(c,c+1,c+2); base(c+3,c+4,c+5);
        base(c,c+6,c+8); base(c+3,c+6,c+9);
        base(c+1,c+4,c+10); base(c+2,c+7,c+11); base(c+5,c+7,c+12);
        multiply(Mask(31)<<(c+8));
    } else if (d) {
        n+=2*d;
        for (int i=0;i<d;i++) base(c+i,c+(i+1)%d,c+d+i);
        multiply((bit(d)-1)<<(c+d));
    }
    for (int i=0;i<s;i++) {
        Mask m=Mask(7)<<n;
        n+=3;
        clique(m);
        multiply(m);
    }
    assert(n<=30);
}

// Every candidate selection must contain a perpendicular pair.
// Enumerate its first such pair, excluding earlier pairs in later branches.
Graph banned;
void search() {
    ++search_nodes;
    Graph two{};
    for (int i=0;i<n;i++) EACH(j,graph[i]) two[i]|=graph[j];
    using Edge=pair<int,int>;
    Edge best[16],tmp[16];
    int count=100;
    for (Mask c:clauses) {
        bool hit=false;
        EACH(i,c) if (c&graph[i]) { hit=true; break; }
        if (hit) continue;
        int k=0;
        EACH(i,c) EACH(j,c&(bit(i)-1))
            if (!(banned[i]&bit(j)) && !(two[i]&graph[j])) tmp[k++]={i,j};
        if (!k) return;
        if (k<count) {
            copy(tmp,tmp+k,best);
            count=k;
            if (count==1) break;
        }
    }
    if (count==100) fail("Unresolved selection problem");
    for (int t=0;t<count;t++) {
        auto [i,j]=best[t];
        graph[i]^=bit(j); graph[j]^=bit(i);
        search();
        graph[i]^=bit(j); graph[j]^=bit(i);
        banned[i]^=bit(j);
    }
    for (int t=0;t<count;t++) {
        auto [i,j]=best[t];
        banned[i]^=bit(j);
    }
}

// The remaining case of four singleton bases. A mask uses one bit per
// slot among their 12 rays. Index sets of transversals need at most 81 bits.
using IndexSet=__uint128_t;
struct Pattern {
    Mask edge[12]{};
    vector<Mask> hits;
    vector<IndexSet> left;
    vector<vector<int>> partners;
};
vector<Pattern> patterns;
bool linked[4][4];
int slot[4][4];
void pattern() {
    Pattern t;
    for (int i=0;i<12;i++) t.edge[i]=(Mask(7)<<(3*(i/3)))^bit(i);
    for (int i=1;i<4;i++) for (int j=0;j<i;j++) if (linked[i][j]) {
        int a=3*i+slot[i][j], b=3*j+slot[j][i];
        t.edge[a]|=bit(b); t.edge[b]|=bit(a);
    }
    for (int i=0;i<12;i++) for (int j=0;j<i;j++)
        if (pop(t.edge[i]&t.edge[j])>1) return;
    vector<Mask> trans, hits;
    // Four base-4 digits. Each specifies a slot or the absence of a hit.
    for (int word=0;word<256;word++) {
        Mask m=0;
        for (int i=0;i<4;i++) {
            int a=(word>>(2*i))&3;
            if (a<3) m|=bit(3*i+a);
        }
        bool legal=true;
        EACH(i,m) if (m&t.edge[i]) legal=false;
        if (legal && pop(m)==4) trans.push_back(m);
        bool possible=true;
        for (Mask e:t.edge) if (pop(m&e)>1) possible=false;
        if (possible) hits.push_back(m);
    }
    if (trans.empty()) fail("No singleton transversal");
    t.hits=hits;
    for (Mask m:hits) {
        IndexSet a=0;
        for (int j=0;j<int(trans.size());j++) if (!(m&trans[j])) a|=IndexSet(1)<<j;
        t.left.push_back(a);
    }
    int z=int(hits.size());
    t.partners.resize(z);
    bool active=false;
    for (int i=0;i<z;i++) for (int j=0;j<z;j++)
        if (!(t.left[i]&t.left[j]) && pop(hits[i]&hits[j])<=1) {
            active=true;
            t.partners[i].push_back(j);
        }
    if (active) patterns.push_back(move(t));
}
void rows(int i,int j,int next) {
    if (i==4) { pattern(); return; }
    if (j==4) { rows(i+1,0,0); return; }
    if (!linked[i][j]) { rows(i,j+1,next); return; }
    for (int a=0;a<=next && a<3;a++) {
        slot[i][j]=a;
        rows(i,j+1,max(next,a+1));
    }
}
void prepare() {
    for (int bits=0;bits<64;bits++) {
        int m=bits;
        for (int i=1;i<4;i++) for (int j=0;j<i;j++) {
            linked[i][j]=linked[j][i]=m&1;
            m>>=1;
        }
        rows(0,0,0);
    }
}
Graph needed, chosen;
int ix[31];
Mask active;
void pack(const Pattern& t,Mask done) {
    if (done==active) {
        ++four_leaves;
        Graph b=graph;
        for (int i=0;i<12;i++) b[n+i]=t.edge[i]<<n;
        EACH(i,done) {
            b[i]|=chosen[i]<<n;
            EACH(j,chosen[i]) b[n+j]|=bit(i);
        }
        if (!tester.refuted(n+12,b.data(),1)) fail("Unresolved four-base case");
        return;
    }
    // Choose a ray with many already assigned partners first.
    int u=-1,best=-1;
    EACH(i,active^done) {
        int score=100*pop(needed[i]&done)+pop(needed[i]);
        if (score>best) { best=score; u=i; }
    }
    Mask prior=needed[u]&done;
    auto attempt=[&](int a) {
        if (t.partners[a].empty()) return;
        Mask m=t.hits[a];
        EACH(j,done) {
            if ((prior&bit(j)) && (t.left[a]&t.left[ix[j]])) return;
            if (pop(m&chosen[j])>((graph[u]&graph[j])?0:1)) return;
            if (graph[u]&bit(j))
                EACH(k,m) if (t.edge[k]&chosen[j]) return;
        }
        ix[u]=a;
        chosen[u]=m;
        pack(t,done|bit(u));
    };
    if (prior) {
        for (int a:t.partners[ix[first(prior)]]) attempt(a);
    } else {
        for (int a=0;a<int(t.hits.size());a++) attempt(a);
    }
}
void four() {
    ++four_cases;
    if (patterns.empty()) prepare();
    vector<Mask> optional;
    for (Mask c:clauses) {
        clique(c);
        if (!square()) optional.push_back(c);
        EACH(i,c) graph[i]^=c^bit(i);
    }
    if (optional.size()>=31) fail("Too many optional pairs");
    for (Mask m=0;m<bit(optional.size());m++) {
        core();
        EACH(i,m) clique(optional[i]);
        if (square()) continue;
        needed.fill(0);
        active=0;
        for (Mask c:clauses) {
            int i=first(c), j=first(c^bit(i));
            if (!(graph[i]&bit(j))) {
                needed[i]|=bit(j); needed[j]|=bit(i);
                active|=c;
            }
        }
        if (!active) fail("No compatible pair");
        for (const Pattern& t:patterns) pack(t,0);
    }
}

void investigate(Mask leaves) {
    if ((leaves&~(h|g)) || (close_to(h)&close_to(g))) return;
    ++tests;
    if ((exposed(h)|exposed(g))!=all) return;
    ++valid;
    if ((h&leaves) && (g&leaves) && perfect(all^leaves)) {
        ++outer;
        return;
    }
    int budget=30-rays;
    int pairs=compatible();
    if ((budget<6 && pairs>=1) || (budget<9 && pairs>=3)) {
        ++immediate;
        return;
    }
    ++residual;
    core();
    if (square()) fail("Unexpected square in input");
    if (tester.refuted(n,graph.data(),1)) {
        ++at_start;
        return;
    }
    if (budget>=15) fail("Larger remainder");
    for (int d:{0,5,7,-7}) {
        int cost=d==-7?13:2*d;
        if (cost>budget) continue;
        int s=(budget-cost)/3;
        core();
        if (s==4) {
            assert(!d);
            four();
        } else {
            ++easy_cases;
            add_remainder(d,s);
            banned.fill(0);
            search();
        }
    }
}
void read_graph() {
    ++inputs;
    int order=line.at(0)-63;
    if (order<6 || order>20 || order%2 || (v && v!=order)) fail("Unexpected order");
    v=order; all=bit(v)-1;
    fill(adj,adj+v,0);
    int m=0, edges=0;
    for (int i=1;i<v;i++) for (int j=0;j<i;j++,m++) {
        if (((line.at(1+m/6)-63)>>(5-m%6))&1) {
            flip(bit(i)|bit(j));
            ++edges;
        }
    }
    rays=3*v-edges;
    if (rays>30) fail("Too many rays");
    Mask leaves=0;
    EACH(i,all) {
        if (pop(adj[i])>3) fail("Degree above three");
        if (pop(adj[i])==1) leaves|=bit(i);
    }
    if (pop(leaves)>2) return;
    vector<Mask> matching, mandatory;
    if (!perfect(all,&matching)) return;
    for (Mask e:matching) if (!omitting(e,all)) mandatory.push_back(e);
    for (int i=1;i<int(mandatory.size());i++) for (int j=0;j<i;j++) {
        h=mandatory[i]; g=mandatory[j];
        investigate(leaves);
    }
}
int main() {
    while (getline(cin,line)) read_graph();
    if (!inputs) fail("No input");
    cout<<v<<' '<<inputs<<' '<<tests<<' '<<valid<<' '
        <<outer<<' '<<immediate<<' '<<residual<<' '<<at_start<<' '
        <<easy_cases<<' '<<search_nodes<<' '<<four_cases<<' '<<four_leaves<<endl;
}
