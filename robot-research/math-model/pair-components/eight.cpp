// Seven to nine outside pairs. See 059b through 059e for the two graphs being joined.
#include <algorithm>
#include <array>
#include <set>
#include <bit>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using namespace std;
using Mask = unsigned;
constexpr Mask bit(int i) { return 1u << i; }
#define FOR(i,mask) for (Mask t_##i=(mask),i; t_##i && (i=countr_zero(t_##i),true); t_##i&=t_##i-1)
#if defined(KS_SEVEN)
constexpr int P=7;
#elif defined(KS_NINE)
constexpr int P=9;
#else
constexpr int P=8;
#endif
#ifdef KS_ORDER31
constexpr int Limit=31, MaxEdges=7;
#else
constexpr int Limit=30, MaxEdges=4;
#endif
constexpr int B=2*P, R=Limit-B;
using Graph = array<Mask,Limit>;
using Row = array<Mask,P>;

template<class T> Mask neighbours(Mask set, const T& g) {
    Mask res=0;
    FOR(i,set) res |= g[i];
    return res;
}
void edge(Graph& g,int a,int b) {
    assert(a!=b);
    g[a] |= bit(b);
    g[b] |= bit(a);
}
vector<Mask> triangles(const Graph& g,int n) {
    vector<Mask> bs;
    for (int i=0;i<n;++i) FOR(j,g[i]&(bit(i)-1))
        FOR(k,g[i]&g[j]&(bit(j)-1)) bs.push_back(bit(i)|bit(j)|bit(k));
    return bs;
}
long long graphs, matchings, partitions, cores, supports, maps, candidates;
long long rejected[Limit+1]{};

// Terminal indices are the classes of a partition of the outside pairs.
// allowed and contact are A and C in 059. We keep the original graph,
// including the outside endpoints belonging to each terminal.
struct Pattern {
    array<Mask,B> g;
    bitset<1<<P> live; // selecting this set of normals allows a transversal
    Row members, allowed, contact, required;
    int n, used, edges, seq[P];
    // When the last member of a minimal successful set of terminals
    // is placed, check whether all its members can already be chosen.
    vector<unsigned short> test[P];
    void checks(){
        Mask placed=0;
        for(int d=0;d<n;d++){
            int u=seq[d];
            Mask previous=placed;
            placed|=bit(u);
            if(d<2)continue;
            for(Mask q=previous;q;q=(q-1)&previous){
                if(popcount(q)<2)continue;
                Mask witnesses=q|bit(u);
                if(!live[witnesses])continue;
                bool minimal=true;
                FOR(i,witnesses)if(live[witnesses^bit(i)]){minimal=false;break;}
                if(minimal)test[d].push_back(witnesses);
            }
            sort(test[d].begin(),test[d].end(),[](int a,int b){return popcount(unsigned(a))<popcount(unsigned(b));});
        }
    }
    void order() {
        edges=used=0;
        for (int i=0;i<n;++i) {
            required[i]=contact[i]&~allowed[i];
            edges+=popcount(required[i]);
            used+=bool(required[i]);
        }
        edges/=2;
        Mask chosen=0;
        for (int j=0;j<n;++j) {
            int best=-1,score=-1;
            FOR(i,(bit(n)-1)&~chosen) {
                int s=10000*popcount(required[i]&chosen)
                     +1000*popcount(required[i])+30*popcount(chosen&~allowed[i])+n-popcount(allowed[i]);
                if (s>score) { score=s; best=i; }
            }
            assert(bool(required[best])==(j<used));
            chosen|=bit(best);
            seq[j]=best;
        }
    }
};
vector<Pattern> patterns[29];

// Only on the new nine-pair run. Shortlist the degree histograms
// actually available for the few supports admitting five or more edges.
bool building=false;
set<unsigned long long> histograms;
void record(const Mask* adj,int m,int n,int e) {
    if (e<5) return;
    vector<pair<int,int>> pairs;
    for(int i=0;i<n;++i) FOR(j,adj[i]&(bit(i)-1)) pairs.emplace_back(i,j);
    assert(int(pairs.size())==e && e<=MaxEdges);
    for(Mask a=0;a<bit(e);++a)if(popcount(a)>=5) {
        int d[R]{};
        FOR(k,a) {
            auto [i,j]=pairs[k];
            ++d[i]; ++d[j];
        }
        bool ok=true;
        unsigned long long h=0;
        for(int i=0;i<n;++i) {
            if(d[i]) h+=1ULL<<(4*d[i]);
            else if(i>=m)ok=false;
        }
        if(ok)histograms.insert(h);
    }
}

struct Outside {
    array<Mask,B> g;
    Row pair{}, contacts{}, different{}, part{};
    bool hit[1<<P]{};
    static constexpr Mask all=bit(P)-1;

    void mark(int i, Mask covered, Mask banned) {
        if (i==P) { hit[covered]=true; return; }
        mark(i+1,covered,banned);
        FOR(x,pair[i]&~banned) mark(i+1,covered|bit(i),banned|g[x]);
    }
    void quotient(Mask remaining,int n) {
        if (remaining) {
            int i=countr_zero(remaining);
            Mask options=(remaining^bit(i))&~different[i];
            for (Mask sub=options;;sub=(sub-1)&options) {
                Mask block=bit(i)|sub;
                if (!(neighbours(block,different)&block) && !hit[all^block]) {
                    part[n]=block;
                    quotient(remaining^block,n+1);
                }
                if (!sub) break;
            }
            return;
        }
        ++partitions;
        Pattern p{};
        p.g=g;
        p.n=n;
        for (int i=0;i<n;++i) {
            p.members[i]=neighbours(part[i],pair);
            for (int j=0;j<n;++j) if (i!=j) {
                if (neighbours(part[i],contacts)&part[j]) p.contact[i]|=bit(j);
                if (!hit[all^part[i]^part[j]]) p.allowed[i]|=bit(j);
            }
        }
        p.order();
        if constexpr (P==9) {
            // The bound is checked separately when generating the supports.
            if (p.edges>MaxEdges) return;
            if (p.edges>4) {
                unsigned long long h=0;
                for(int i=0;i<n;++i) if(p.required[i])
                    h+=1ULL<<(4*popcount(p.required[i]));
                if(!histograms.contains(h))return;
            }
            for (Mask i=0;i<bit(n);++i) p.live[i]=hit[all^neighbours(i,part)];
        } else {
            assert(p.edges>=3 && p.used>=4);
        }
        // This extra pruning is only worthwhile on the sparser lists.
        if (P==9 && p.edges<3) p.checks();
        patterns[p.edges].push_back(std::move(p));
    }
    void match(Mask left,int pos) {
        if (left) {
            int i=countr_zero(left);
            FOR(j,g[i]&left) {
                pair[pos]=bit(i)|bit(j);
                match(left^pair[pos],pos+1);
            }
            return;
        }
        ++matchings;
        fill_n(hit,1<<P,false);
        mark(0,0,0);
        for (int i=0;i<P;++i) {
            Mask d=neighbours(pair[i],g), far=d|neighbours(d,g);
            contacts[i]=different[i]=0;
            for (int j=0;j<P;++j) if (i!=j) {
                if (d&pair[j]) contacts[i]|=bit(j);
                if (far&pair[j]) different[i]|=bit(j);
            }
        }
        quotient(all,0);
    }
    void read(const string& s) {
        assert(s.size()==1+(B*(B-1)/2+5)/6 && s[0]==B+63);
        g.fill(0);
        int k=0;
        for (int i=0;i<B;++i) for (int j=0;j<i;++j,++k)
            if ((s[1+k/6]-63)>>(5-k%6)&1) {
                g[i]|=bit(j);
                g[j]|=bit(i);
            }
        ++graphs;
        match(bit(B)-1,0);
    }
};

// For dot expansions with exactly two nonzero terms, signs must differ.
// The last bit is the constant in an affine equation over the two-element field.
constexpr int Dots=Limit*(Limit-1)/2;
using Equation = bitset<Dots+1>;
int indexOf(int i,int j) {
    if (i<j) swap(i,j);
    assert(i!=j);
    return i*(i-1)/2+j;
}
bool refuted(const Graph& g,int n) {
    array<Equation,Dots> pivot{};
    for (Mask b:triangles(g,n)) {
        Mask rest=(bit(n)-1)^b;
        FOR(i,rest) FOR(j,rest&(bit(i)-1)) {
            Mask terms=b&~(g[i]|g[j]);
            bool ij=!(g[i]&bit(j));
            int k=popcount(terms)+ij;
            if (k==1) return true;
            if (k!=2) continue;
            Equation row;
            if (ij) row.set(indexOf(i,j));
            else row.set(Dots);
            FOR(x,terms) {
                row.flip(indexOf(i,x));
                row.flip(indexOf(j,x));
            }
            int t=0;
            for (;t<Dots;++t) if (row[t]) {
                if (!pivot[t][t]) { pivot[t]=row; break; }
                row^=pivot[t];
            }
            if (t==Dots && row[Dots]) return true;
        }
    }
    return false;
}

using Record=bitset<512>;
struct Vertex {
    Mask links; // neighbours in the triangle-covered part
    Record live;
    bool possible=false;
};

struct Placement {
    int m,n; // size of H and current size of its extension
    Graph g{};
    vector<Mask> bs, colours;
    vector<Vertex> list;
    int slot[R],where[P];
    Mask near[R], logical[R];
    const Pattern* pat;

    // For nine pairs use up to 64 automorphisms of the old graph.
    // These act on proposed outside neighbours by permuting their sets.
    using Perm = unsigned long long;
    Perm active;
    vector<Perm> fixed,lower;
    int order[R],image[R];
    unsigned count;
    int demand[1<<R];
    void automorph(int d,Mask occupied){
        if(count==64) return;
        if(d==m){
            Perm b=Perm(1)<<count;
            ++count;
            for(int i=0;i<m;++i){
                if(image[i]==i) fixed[i]|=b;
                if(image[i]<i) lower[i]|=b;
            }
            for(int i=m;i<int(list.size());++i){
                Mask a=list[i].links, t=0;
                FOR(j,a)t|=bit(image[j]);
                if(t==a)fixed[i]|=b;
                if(t<a)lower[i]|=b;
            }
            return;
        }
        int v=order[d];
        FOR(i,(bit(m)-1)&~occupied){
            if(popcount(g[v])!=popcount(g[i]))continue;
            bool ok=true;
            for(int j=0;j<d;++j){
                int u=order[j];
                if(bool(g[v]&bit(u))!=bool(g[i]&bit(image[u]))){ok=false;break;}
            }
            if(ok){image[v]=i;automorph(d+1,occupied|bit(i));}
        }
    }
    void initialise(){
        for(int i=0;i<m;i++)order[i]=i;
        stable_sort(order,order+m,[&](int a,int b){return popcount(g[a])>popcount(g[b]);});
        count=0; fixed.assign(list.size(),0);lower.assign(list.size(),0);
        automorph(0,0);
        // Each unused H ray of degree two must either be a terminal
        // or have a neighbour at one of the still unplaced terminals.
        demand[0]=0;
        for(Mask a=1;a<bit(m);a++){
            auto i=countr_zero(a);
            demand[a]=1+demand[a^bit(i)];
            for(int j=m;j<int(list.size());j++)if(list[j].links&bit(i))
                demand[a]=min(demand[a],1+demand[a&~list[j].links]);
        }
    }
    void colour(Mask yes, Mask no) {
        Mask options=0;
        for (Mask b:bs) if (!(b&yes)) {
            Mask h=b&~no;
            if (!h) return;
            if (!options || popcount(h)<popcount(options)) options=h;
        }
        if (!options) { colours.push_back(yes); return; }
        FOR(x,options) colour(yes|bit(x),no|g[x]);
    }
    void outside(Mask d, Mask free) {
        Vertex a{};
        a.links=d;
        for (int j=0;j<int(colours.size());++j)
            if (!(colours[j]&d)) a.live.set(j);
        if (a.live.any()) list.push_back(a);
        FOR(i,free) outside(d|bit(i),free&(bit(i)-1)&~near[i]);
    }
    bool prepare() {
        bs=triangles(g,m);
        if (bs.size()<11-P) return false;
        colours.clear();
        colour(0,0);
        assert(!colours.empty() && colours.size()<=512);
        list.clear();
        for (int i=0;i<m;++i) {
            Vertex a{};
            a.links=g[i];
            near[i]=bit(i)|g[i]|neighbours(g[i],g);
            for (int j=0;j<int(colours.size());++j)
                if (colours[j]&bit(i)) a.live.set(j);
            if (a.live.none()) return false;
            list.push_back(a);
            slot[i]=i;
        }
        if (m<R) outside(0,bit(m)-1);
        for (int j=m;j<int(list.size());++j) for (int i=0;i<j;++i) {
            if (i<m && (list[j].links&bit(i))) continue;
            if (i>=m && (m+2>R || popcount(list[i].links&list[j].links)>1)) continue;
            if ((list[i].live&list[j].live).none())
                list[i].possible=list[j].possible=true;
        }
        return true;
    }

    bool disjoint(int i,int j) const {
        return (list[slot[i]].live&list[slot[j]].live).none();
    }
    // A vertex outside H cannot lie in a triangle, or in a square.
    bool insert(int a) {
        Mask d=list[a].links;
        for (int i=m;i<n;++i) if (popcount(g[i]&d)>1) return false;
        slot[n]=a;
        g[n]=d;
        FOR(i,d) g[i]|=bit(n);
        ++n;
        return true;
    }
    void pop() {
        --n;
        FOR(i,g[n]) g[i]^=bit(n);
        g[n]=0;
    }

    // Extra check for nine pairs. Try all maximal selections of the
    // terminals outside H that are compatible with a colouring of H.
    Mask slots[R];
    bool good(Mask trials,Mask used,const Graph& x) {
        if (!trials) return pat->live[used];
        int i=countr_zero(trials);
        Mask left=trials^bit(i);
        if (good(left&~x[i],used|slots[i],x)) return true;
        // An isolated remaining terminal can always be selected.
        return (left&x[i]) && good(left,used,x);
    }
    bool colourable(const Graph& x) {
        for (Mask c:colours) {
            Mask used=0,ban=0;
            FOR(i,c) {used|=slots[i]; ban|=x[i];}
            if (good((bit(n)-bit(m))&~ban,used,x)) return true;
        }
        return false;
    }

    // Complete just the unknown edges between terminals outside H.
    // No such edge may introduce a triangle or a square.
    void complete(Graph& x, const vector<pair<int,int>>& pending, int pos) {
        if (pos<int(pending.size())) {
            auto [i,j]=pending[pos];
            complete(x,pending,pos+1);
            if (!(x[i]&x[j]) && !(neighbours(x[i],x)&x[j])) {
                edge(x,i,j);
                complete(x,pending,pos+1);
                x[i]^=bit(j); x[j]^=bit(i);
            }
            return;
        }
        for (int i=0;i<n;++i) if (popcount(x[i])<3) return;
        if (P==9 && colourable(x)) return;
        ++candidates;
        if (!refuted(x,n+B)) {
            cout<<n+B;
            for (int i=0;i<n+B;++i) cout<<' '<<x[i];
            cout<<'\n';
            return;
        }
        ++rejected[n+B];
    }
    void join() {
        ++maps;
        const Pattern& p=*pat;
        if constexpr (P==9) {
            fill_n(slots,n,0);
            for (int i=0;i<p.n;++i) slots[where[i]]=bit(i);
        }
        Graph x=g;
        // A solution avoiding every still possible extra edge works
        // in every completion.
        if constexpr (P==9){
            Graph all=g;
            for(int u=0;u<p.n;u++)for(int v=0;v<u;v++){
                int i=where[u],j=where[v];
                if(i<m||j<m||(p.contact[u]&bit(v)))continue;
                if(!(g[i]&g[j]) && !(neighbours(g[i],g)&g[j]))edge(all,i,j);
            }
            if(colourable(all))return;
        }
        for (int i=0;i<B;++i) x[n+i]=p.g[i]<<n;
        for (int i=0;i<p.n;++i) FOR(j,p.members[i]) edge(x,where[i],n+j);
        vector<pair<int,int>> pending;
        for (int u=0;u<p.n;++u) for (int v=0;v<u;++v) {
            int i=where[u],j=where[v];
            if (i<m || j<m || (p.contact[u]&bit(v))) continue;
            if (P!=9 && !(p.allowed[u]&bit(v)) && !disjoint(i,j)) {
                if ((x[i]&x[j]) || (neighbours(x[i],x)&x[j])) return;
                edge(x,i,j);
            } else if (!(x[i]&bit(j))) pending.emplace_back(i,j);
        }
        complete(x,pending,0);
    }
    bool fits(int d,int i) const {
        const Pattern& p=*pat;
        int u=p.seq[d];
        for (int j=0;j<d;++j) {
            int v=p.seq[j],k=where[v];
            if (p.contact[u]&bit(v)) {
                if (g[i]&bit(k)) return false;
                if (!(p.allowed[u]&bit(v)) && !disjoint(i,k)) return false;
            } else if (!(p.allowed[u]&bit(v)) && (i<m || k<m)) {
                if (!(g[i]&bit(k)) && !disjoint(i,k)) return false;
            }
        }
        return true;
    }
    Mask low;
    // The mask extends to a solution unless an edge between
    // two new terminals can prevent that joint choice.
    bool impossible(int d){
        const auto& p=*pat;
        for(Mask mask:p.test[d]){
            Record live;
            live.set();
            Mask news=0;
            FOR(j,mask){
                int h=where[j];
                if(h>=m)news|=bit(j);
                live&=list[slot[h]].live;
                if(live.none())break;
            }
            if(live.none())continue;
            bool can=false;
            FOR(u,news){
                int i=where[u];
                FOR(v,news&(bit(u)-1)&~p.contact[u]){
                    int j=where[v];
                    if((g[i]&bit(j))||(!(g[i]&g[j]) && !(neighbours(g[i],g)&g[j]))){
                        can=true;break;
                    }
                }
                if(can)break;
            }
            if(!can)return true;
        }
        return false;
    }
    void assign(int d,int i,Mask occupied){
        const Pattern& p=*pat;
        int u=p.seq[d];
        where[u]=i;
        if constexpr (P!=9) {
            place(d+1,occupied|bit(i));
            return;
        }
        // Insert forced edges between two new vertices as soon as
        // both are known. Check for triangles and four-cycles.
        Mask added=0;
        bool ok=true;
        if(i>=m)for(int j=0;j<d;++j){
            int v=p.seq[j],k=where[v];
            if(k<m || (p.allowed[u]&bit(v)) || disjoint(i,k)) continue;
            if((g[i]&g[k])||(neighbours(g[i],g)&g[k])){ok=false;break;}
            edge(g,i,k);
            added|=bit(k);
        }
        if(ok && !impossible(d)){
            Perm saved=active;
            active&=fixed[slot[i]];
            Mask oldlow=low;
            if(i>=m)low&=~list[slot[i]].links;
            place(d+1,occupied|bit(i));
            low=oldlow;
            active=saved;
        }
        FOR(k,added) {g[k]^=bit(i);g[i]^=bit(k);}
    }
    void place(int d,Mask occupied) {
        const Pattern& p=*pat;
        if (d==p.used && ((bit(n)-bit(m))&~occupied)) return;
        if (d==p.n) { join(); return; }
        if(P==9 && d>=p.used){
            Mask left=low&~occupied;
            if(p.n-d<demand[left]||(n==R && p.n-d<popcount(left)))return;
        }
        assert(d<P);
        int u=p.seq[d];
        Mask options=(bit(n)-1)&~occupied;
        if (d<p.used) for (int j=0;j<d;++j)
            if (p.required[u]&bit(p.seq[j])) options&=logical[where[p.seq[j]]];
        FOR(i,options) {
            if(P==9 && lower[slot[i]]&active)continue;
            if (d<p.used && popcount(logical[i])<popcount(p.required[u])) continue;
            if (!fits(d,i)) continue;
            assign(d,i,occupied);
        }
        // A terminal isolated in L need not be among the preliminary slots.
        if (d>=p.used && n<R) for (int j=m;j<int(list.size());++j) {
            if (P==9 && lower[j]&active)continue;
            if (!insert(j)) continue;
            if (fits(d,n-1)) {
                assign(d,n-1,occupied);
            }
            pop();
        }
    }

    // Guess all the vertices outside H that will be used by edges of L.
    void extend(int start) {
        Mask used=0;
        int e=0;
        fill_n(logical,n,0);
        for (int i=0;i<n;++i) for (int j=0;j<i;++j)
            if (!(g[i]&bit(j)) && disjoint(i,j)) {
                logical[i]|=bit(j); logical[j]|=bit(i);
                used|=bit(i)|bit(j); ++e;
            }
        if ((P==9 || (e>=3 && popcount(used)>=4)) && !((bit(n)-bit(m))&~used)) {
            low=0;
            if constexpr (P==9) {
                // In a two-term test involving two new vertices at an
                // old basis their nonadjacency follows from no squares.
                if (refuted(g,n)) return;
                assert(e<=MaxEdges);
                if (building) record(logical,m,n,e);
                for (int j=0;j<m;j++) if (popcount(g[j])<3) low|=bit(j);
                active=~Perm(0);
                for(int j=m;j<n;j++)active&=fixed[slot[j]];
            }
            ++supports;
            for (int i=0;i<=min(e,28);++i) for (const Pattern& p:patterns[i])
                if (p.used<=popcount(used) && p.used>=n-m) {
                    pat=&p;
                    place(0,0);
                }
        }
        if (n<R && n-m<P) for (int i=start;i<int(list.size());++i) {
            if (!list[i].possible || !insert(i)) continue;
            extend(i);
            pop();
        }
    }
    void read(const string& s) {
        g.fill(0);
        istringstream input(s);
        m=0;
        while (input>>g[m]) ++m;
        assert(0<m && m<=R);
        if (!prepare()) return;
        if constexpr (P==9) initialise();
        ++cores;
        n=m;
        extend(m);
        assert(n==m);
    }
};
}

int main(int argc,char** argv) {
    assert(argc==2);
    string s;
    Placement b;
    vector<string> inside;
    while(getline(cin,s))inside.push_back(s);
    if constexpr(P==9 && Limit==31) {
        building=true;
        for (auto& t:inside) b.read(t);
        building=false;
        cores=supports=0;
    }
    Outside a;
    ifstream input(argv[1]);
    assert(input.good());
    while (input>>s) a.read(s);
    cerr<<"graphs, matchings, partitions "<<graphs<<' '<<matchings<<' '<<partitions<<'\n';
    if constexpr (P==9) {
        cerr<<"short lists";
        for (int k=0;k<=MaxEdges;k++) cerr<<' '<<patterns[k].size();
        cerr<<'\n';
    }
    for (auto& t:inside) b.read(t);
    cerr<<"cores, supports, maps, candidates "<<cores<<' '<<supports<<' '
        <<maps<<' '<<candidates<<'\n';
    for (int n=0;n<=Limit;++n) if (rejected[n]) cerr<<n<<' '<<rejected[n]<<'\n';
}
