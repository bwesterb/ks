// 057zzbf. Bound the number of old colourings killed by one new component.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Use assertions in this verifier.
#endif

namespace {
using U=uint32_t;
constexpr int M=6, D=192, N=25, P=N+1;

// Contact options at a new vertex. Option 0 has no old neighbours,
// 1..25 a single old neighbour, 26 onwards at least two.
struct Domain {
    array<uint64_t,3> words{};
    void add(int i) { words[i>>6]|=uint64_t(1)<<(i&63); }
    void del(int i) { words[i>>6]&=~(uint64_t(1)<<(i&63)); }
    void meet(const Domain& t) {
        for (int i=0; i<3; i++) words[i]&=t.words[i];
    }
    void avoid(const Domain& t) {
        for (int i=0; i<3; i++) words[i]&=~t.words[i];
    }
    int size() const {
        return popcount(words[0])+popcount(words[1])+popcount(words[2]);
    }
};
using Choices=array<Domain,M>;
U bit(int i) { return U(1)<<i; }
int fst(U t) { assert(t); return countr_zero(t); }

// Generate every connected square-free graph, retaining the least
// edge word under permutations. Independent sets must meet all triangles.
struct Shape {
    int m;
    U G[M]{},tri=0;
    vector<U> independent;
    Shape(int m,U e):m(m) {
        int k=0;
        for (int i=0; i<m; i++) for (int j=0; j<i; j++,k++) if (e&bit(k)) {
            G[i]|=bit(j);
            G[j]|=bit(i);
        }
        for (int i=0; i<m; i++) for (int j=0; j<i; j++) {
            U t=G[i]&G[j];
            if (popcount(t)>1) return;
            if (t && (G[i]&bit(j))) tri|=bit(i)|bit(j)|t;
        }
        U R=1;
        for (int i=0; i<m; i++) for (U t=R; t; t&=t-1) R|=G[fst(t)];
        if (R!=bit(m)-1) return;
        array<int,M> a{0,1,2,3,4,5};
        do {
            U q=0;
            k=0;
            for (int i=0; i<m; i++) for (int j=0; j<i; j++,k++)
                if (G[a[i]]&bit(a[j])) q|=bit(k);
            if (q<e) return;
        } while (next_permutation(a.begin(),a.begin()+m));
        for (U c=0; c<bit(m); c++) {
            bool ok=true;
            for (int i=0; i<m; i++) if ((G[i]&c) && (c&bit(i))) ok=false;
            for (int i=0; i<m; i++) for (int j=0; j<i; j++) {
                U h=G[i]&G[j];
                if ((G[i]&bit(j)) && h && !((bit(i)|bit(j)|h)&c)) ok=false;
            }
            if (ok) independent.push_back(c);
        }
        assert(!independent.empty());
    }
};

struct Search {
    int id,colors,count;
    U adj[N],select[N]{},O[D]{},forbid[D]{},C[D][2]{},all;
    Domain common[D],link[D];
    U geometry[D][D]{},complete_need,all_contacts[D]{};
    bool complete[D]{};

    void read(int label) {
        cin>>id>>colors>>count;
        assert(cin && id==label && count+P<=D && 17<=colors && colors<32);
        count+=P;
        all=bit(colors)-1;
        for (int i=0; i<colors; i++) {
            U u;
            cin>>u;
            assert(cin && u<bit(N));
            for (; u; u&=u-1) select[fst(u)]|=bit(i);
        }
        for (int j=0; j<N; j++) {
            cin>>adj[j];
            O[1+j]=bit(j);
        }
        for (int i=P; i<count; i++) {
            cin>>O[i];
            assert(cin && O[i]<bit(N) && popcount(O[i])>=2);
        }
        // Same order as combinations(available.values(),2) in pair_reduce.py.
        for (int i=P; i<count; i++) for (int j=i+1; j<count; j++) {
            cin>>geometry[i][j];
            geometry[j][i]=geometry[i][j];
            assert(popcount(O[i]&O[j])<2);
        }
        assert(cin);
        // C[a][b] is a set of old colourings. Enforce all old
        // contacts and old-pair completions if this vertex has bit b.
        complete_need=all;
        int singletons=0;
        for (int a=0; a<count; a++) {
            C[a][0]=C[a][1]=all_contacts[a]=all;
            for (U t=O[a]; t; t&=t-1) {
                int j=fst(t);
                forbid[a]|=adj[j];
                C[a][1]&=~select[j];
                all_contacts[a]&=select[j];
                for (U q=O[a]&adj[j]; q; q&=q-1) {
                    C[a][0]&=select[j]|select[fst(q)];
                    complete[a]=true;
                }
            }
            complete_need&=C[a][0];
            singletons+=complete[a] && popcount(O[a])>=3;
        }
        assert(singletons<=1);
        for (int a=0; a<count; a++) for (int b=0; b<count; b++) {
            if (O[a]&O[b]) common[a].add(b);
            if (forbid[a]&O[b]) continue; // square through two old neighbours
            if (a>=P && b>=P && !(geometry[a][b]&bit(N))) continue;
            link[a].add(b);
        }
    }

    const Shape* s;
    int m,d[M]{};
    uint64_t nodes=0,leaves=0;

    // Set all unassigned vertices to zero. At an incomplete node
    // use sufficient conditions for every completion of the contacts.
    // At a leaf this counts all extendible old colourings exactly.
    bool enough(U left) {
        U acceptable=0;
        const U done=(bit(m)-1)^left;
        for (U c:s->independent) if (!(c&left)) {
            U q=left ? complete_need : all;
            for (U t=done; t && q; t&=t-1) {
                int i=fst(t);
                q&=C[d[i]][(c>>i)&1];
                if (bit(i)&c) continue;
                for (U z=s->G[i]&(bit(i)-1)&~c&done; z; z&=z-1) {
                    U a=O[d[i]]&O[d[fst(z)]];
                    if (a) {
                        assert(has_single_bit(a));
                        q&=select[fst(a)];
                    }
                }
            }
            for (U t=left; t && q; t&=t-1) {
                int i=fst(t);
                for (U z=s->G[i]&~c; z; z&=z-1) {
                    int j=fst(z);
                    if (s->G[i]&s->G[j]) continue; // already in an internal basis
                    if (left&bit(j)) {
                        q=0;
                        break;
                    }
                    q&=all_contacts[d[j]];
                }
            }
            acceptable|=q;
            if (3*(colors-popcount(acceptable))<=8*m+(m==1)) return true;
        }
        return false;
    }

    void step(U left,Choices Q) {
        nodes++;
        if (!left) {
            leaves++;
            assert(enough(0));
            return;
        }
        if (enough(left)) return;
        int n=1000000,i=-1;
        for (U t=left; t; t&=t-1) {
            int k=fst(t),u=Q[k].size();
            if (!u) return;
            if (m==6) u=100*u/(2+popcount(s->G[k]));
            if (u<n) { n=u; i=k; }
        }
        left^=bit(i);
        const U done=(bit(m)-1)^left;
        for (int w=0; w<3; w++) for (uint64_t u=Q[i].words[w]; u; u&=u-1) {
            d[i]=w*64+countr_zero(u);
            int a=d[i];
            Choices R=Q;
            bool ok=true;
            for (U t=left; t; t&=t-1) {
                int j=fst(t);
                if (a>=P) R[j].del(a); // a specified common normal is unique
                if (s->G[i]&bit(j)) R[j].meet(link[a]);
                if (s->G[i]&s->G[j]) R[j].avoid(common[a]);
            }
            for (U t=done; t && ok; t&=t-1) {
                int j=fst(t),b=d[j],f=-1;
                bool base=complete[b] || (s->tri&bit(j));
                for (U q=s->G[j]&done; q; q&=q-1) {
                    int z=d[fst(q)];
                    if (O[z]&O[b]) base=true;
                    // If j has one old contact, it lies in the same
                    // plane as all specified neighbours of j.
                    if (z>=P && 0<b && b<P) {
                        if (f<0) f=z;
                        else if (!(geometry[f][z]&O[b])) ok=false;
                    }
                }
                if (!base) {
                    U z=s->G[j]&left;
                    if (!z) ok=false;
                    else if (has_single_bit(z)) R[fst(z)].meet(common[b]);
                }
            }
            if (ok) step(left,R);
        }
    }

    void run(const Shape& S) {
        s=&S;
        m=s->m;
        Choices Q{};
        for (int i=0; i<m; i++) {
            int u=popcount(s->G[i]);
            for (int a=0; a<count; a++) {
                if (popcount(O[a])+u<3) continue;
                if (!(s->tri&bit(i)) && !complete[a] && (!u || !O[a])) continue;
                Q[i].add(a);
            }
        }
        step(bit(m)-1,Q);
    }
};
}

int main() {
    vector<Shape> list;
    for (int m=1; m<=M; m++) for (U e=0; e<bit(m*(m-1)/2); e++) {
        Shape s(m,e);
        if (!s.independent.empty()) list.push_back(s);
    }
    assert(list.size()==34);
    for (int label:{5,6,7,8,9,10,11,16}) {
        Search x{};
        x.read(label);
        for (auto& q:list) x.run(q);
        cout<<x.id<<' '<<x.colors<<' '<<x.count-P<<' '<<x.nodes<<' '<<x.leaves<<endl;
    }
}
