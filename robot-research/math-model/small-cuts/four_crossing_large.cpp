// 057zzbr. Rebuild A, add its copied centres, join with all
// compatible B records. Args K N BFILE. Input from --list 16.
#define KS_FOUR_CROSSING_TABLES
#include "four_crossing_small.cpp"
#include <fstream>
#include <map>
#include <numeric>
#include <set>

namespace {
int K,N;

struct Small {
    int m;
    array<Mask,16> g;
    array<int,4> marks;
};
struct Row {
    int index;
    array<int,4> rep;
};
struct Catalogue {
    vector<Small> list;
    map<pair<Mask,Mask>,vector<Row>> by;
    vector<const vector<Row>*> compatible[65536];
    bool possible[65536]{};
    uint64_t stats[5]{};

    void read(const char* file) {
        initialise_four();
        ifstream f(file);
        int m;
        while (f>>m) {
            Mask u,C,D,copies;
            f>>u>>C>>D>>copies;
            Small b{};
            b.m=m;
            for (int i=0; i<m; ++i) f>>b.g[i];
            assert(f && m<=16 && rich[65535^D]);
            if (m+N+K>35 || (K==3 && !copies)) continue;
            int h=0;
            for (Mask q=C; q; q&=q-1) b.marks[h++]=first(q);
            assert(h==4);
            int id=list.size();
            list.push_back(b);
            array<int,4> ord{0,1,2,3};
            do {
                Row row{id};
                for (int i=0; i<4; ++i) row.rep[i]=b.marks[ord[i]];
                if (K==3 && !(copies&bit(row.rep[3]))) continue;
                Mask z=0,R=65535;
                for (Mask q=D; q; q&=q-1) {
                    int i=first(q),v=0;
                    for (int j=0; j<4; ++j) if (i&bit(ord[j])) v|=bit(j);
                    z|=bit(v);
                }
                for (int j=0; j<4; ++j) for (int i=0; i<j; ++i)
                    if (b.g[row.rep[i]]&bit(row.rep[j])) R&=~(ones[i]&ones[j]);
                by[{z,R}].push_back(row);
            } while (next_permutation(ord.begin(),ord.end()));
        }
        assert(f.eof() && !by.empty());
        uint64_t pairs=0,raw=0;
        for (const auto& [key,group]:by) {
            auto [D,R]=key;
            raw+=group.size();
            for (Mask t=D; t; t=(t-1)&D) if (rich[t] && prescribe[t&R]) {
                compatible[t].push_back(&group);
                possible[t]=true;
                ++pairs;
            }
        }
        // Downward closure for testing partially read A types.
        int yes=count(possible,possible+65536,true);
        for (int j=0; j<16; ++j) for (Mask t=0; t<65536; ++t)
            if ((t&bit(j)) && possible[t]) possible[t^bit(j)]=true;
        cerr<<"catalogue "<<list.size()<<" "<<raw<<" "<<by.size()<<" "<<pairs
            <<" "<<yes<<" "<<count(possible,possible+65536,true)<<"\n";
    }

    void combine(const array<int,4>& pos,const Row& row) {
        ++stats[0];
        const auto& b=list[row.index];
        int idx[16];
        fill_n(idx,b.m,-1);
        for (int i=0; i<4; ++i) idx[row.rep[i]]=pos[i];
        for (int i=0; i<b.m; ++i) if (idx[i]<0) {
            idx[i]=n;
            g[n++]=0;
        }
        assert(n==N+K+b.m-4 && n<=31);
        for (int i=0; i<b.m; ++i)
            for (Mask q=b.g[i]; q; q&=q-1) g[idx[i]]|=bit(idx[first(q)]);
        for (int k=0; k<4; ++k) for (int j=0; j<k; ++j)
            if (popcount(g[pos[k]]&g[pos[j]])>1) return;
        ++stats[1];
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j)
            if (popcount(g[i]&g[j])>1) return;
        ++stats[2];
        if (!paths<31>()) return;
        ++stats[3];
        cosine::Test t;
        if (t.refuted(n,g,8)) return;
        ++stats[4];
        cout<<K<<" "<<N<<" "<<n;
        for (int i=0; i<n; ++i) cout<<" "<<g[i];
        cout<<endl;
    }

    void join(int s,Mask T) {
        array<int,4> pos{N,N+1,N+2,K==4?N+3:s};
        Mask save[20];
        copy_n(g,n,save);
        for (const auto* group:compatible[T]) for (const auto& row:*group) {
            combine(pos,row);
            n=N+K;
            copy_n(save,n,g);
        }
    }
};
Catalogue cat;

struct Pattern {
    array<Mask,8> graph{},less{};
    array<int,8> order{};
};
vector<Pattern> shapes[9];

void patterns(int u) {
    if (!u) {
        shapes[0].push_back({});
        return;
    }
    set<Mask> done;
    for (auto& prev:shapes[u-1]) for (Mask nb=0; nb<bit(u-1); ++nb) {
        Pattern P;
        auto& adj=P.graph;
        adj=prev.graph;
        adj[u-1]=nb;
        bool ok=true;
        for (Mask q=nb; q; q&=q-1) adj[first(q)]|=bit(u-1);
        for (int j=0; j<u-1; ++j) {
            Mask z=adj[j]&nb;
            if (popcount(z)>1 || (z && (nb&bit(j)))) ok=false;
        }
        if (!ok) continue;
        // Minimum number of pieces of size one or adjacent size two.
        auto cover=[&](auto&& self,Mask left)->int {
            if (!left) return 0;
            int t=first(left);
            left&=left-1;
            int best=1+self(self,left);
            for (Mask q=left&adj[t]; q; q&=q-1)
                best=min(best,1+self(self,left^bit(first(q))));
            return best;
        };
        if (cover(cover,bit(u)-1)>4) continue;
        iota(P.order.begin(),P.order.end(),0);
        stable_sort(P.order.begin(),P.order.begin()+u,[&](int i,int j) {
            return popcount(adj[i])<popcount(adj[j]);
        });
        Mask best=~Mask(0);
        array<int,8> perm{};
        // Canonical key and the first moved vertex of each automorphism.
        auto rec=[&](auto&& self,int i,Mask left,Mask code)->void {
            if (i==u) {
                best=min(best,code);
                bool iso=true;
                for (int j=1; j<u && iso; ++j) for (int k=0; k<j; ++k)
                    if (bool(adj[P.order[j]]&bit(P.order[k]))!=
                        bool(adj[perm[j]]&bit(perm[k]))) iso=false;
                if (iso) for (int j=0; j<u; ++j) if (perm[j]!=P.order[j]) {
                    P.less[perm[j]]|=bit(P.order[j]);
                    break;
                }
                return;
            }
            for (Mask p=left; p; p&=p-1) {
                int v=first(p);
                if (popcount(adj[v])!=popcount(adj[P.order[i]])) continue;
                perm[i]=v;
                Mask z=code;
                for (int j=0; j<i; ++j) if (adj[v]&bit(perm[j]))
                    z|=bit(i*(i-1)/2+j);
                self(self,i+1,left^bit(v),z);
            }
        };
        rec(rec,0,bit(u)-1,0);
        if (done.insert(best).second) shapes[u].push_back(P);
    }
}

struct Search {
    int m,u;
    Mask core,missing;
    uint64_t count[9][5]{};
    vector<Mask> avail[3];
    Mask nb[65536]{},contacts[8];
    const Pattern* curr;
    vector<Mask> old,fixed,edges,indep[256],whole;
    Mask ep[4],must,deg[16];
    bool grown,checked,bad;

    void add(int v,Mask T) {
        auto& stats=count[u];
        ++stats[3];
        if (!checked) {
            for (int i=0; i<u; ++i) {
                g[m+i]=(curr->graph[i]<<m)|contacts[i];
                for (Mask q=contacts[i]; q; q&=q-1) g[first(q)]|=bit(m+i);
            }
            n=N;
            bad=!paths<16>();
            checked=true;
        }
        if (bad) return;
        for (int j=0; j<K; ++j) {
            g[N+j]=ep[j];
            for (Mask q=ep[j]; q; q&=q-1) g[first(q)]|=bit(N+j);
        }
        n=N+K;
        if (paths<20>()) {
            ++stats[4];
            cat.join(v,T);
        }
        n=N;
        for (int i=0; i<N; ++i) g[i]&=bit(N)-1;
    }

    void extend_all() {
        if (grown) return;
        whole.clear();
        for (Mask h:colourings) {
            Mask open=0;
            for (int i=0; i<u; ++i) if (!(h&contacts[i])) open|=bit(i);
            for (Mask z:indep[open]) whole.push_back(z|h);
        }
        grown=true;
    }

    void test(int v) {
        ++count[u][2];
        Mask a=ep[0],b=ep[1],c=ep[2],d=K==4?ep[3]:bit(v);
        Mask T=0;
        for (Mask h:whole) {
            int j=int(!(h&a))+2*int(!(h&b))+4*int(!(h&c))+
                  8*int(K==4?!(h&d):bool(h&d));
            T|=bit(j);
            if (!cat.possible[T]) return;
        }
        if (!cat.compatible[T].empty()) add(v,T);
    }

    void select_edges(int j,int start,Mask demand) {
        if (j==K) {
            ++count[u][1];
            if (K==4) {
                assert(!demand);
                extend_all();
                test(0);
                return;
            }
            if (popcount(demand|must)>1) return;
            Mask V=(demand|must)?(demand|must):bit(N)-1;
            extend_all();
            for (Mask t=V; t && !bad; t&=t-1) {
                int i=first(t);
                Mask need=2;
                for (int k=0; k<3; ++k) if (ep[k]&bit(i)) ++need;
                if (deg[i]>=need) test(i);
            }
            return;
        }
        for (int idx=start; idx<=int(edges.size())-(K-j) && !bad; ++idx) {
            Mask d=demand&~edges[idx];
            if (popcount(d)>2*(K-j-1)+4-K) continue;
            ep[j]=edges[idx];
            select_edges(j+1,idx+1,d);
        }
    }

    void inspect(Mask y) {
        ++count[u][0];
        edges=fixed;
        for (int i=0; i<u; ++i) for (Mask q=contacts[i]; q; q&=q-1)
            edges.push_back(bit(m+i)|bit(first(q)));
        if (K==3) {
            for (int i=0; i<m; ++i) deg[i]=popcount(g[i]);
            for (int i=0; i<u; ++i) {
                deg[m+i]=popcount(curr->graph[i])+popcount(contacts[i]);
                for (Mask q=contacts[i]; q; q&=q-1) ++deg[first(q)];
            }
        }
        grown=checked=bad=false;
        must=y;
        select_edges(0,0,missing);
        if (checked) {
            n=m;
            for (int i=0; i<n; ++i) g[i]&=core;
        }
    }

    // Attach vertices in the degree order of the pattern. All
    // old neighbours lie at distance at least three in the core.
    void recurse(int j,Mask need) {
        if (popcount(need)>(u-j)*(m/3)+4-K) return;
        if (j==u) {
            inspect(need);
            return;
        }
        auto& P=*curr;
        int i=P.order[j];
        Mask lower=0;
        for (Mask q=P.less[i]; q; q&=q-1) lower=max(lower,contacts[first(q)]);
        Mask exclude=0,dist2=0,distant=0;
        for (int k=0; k<j; ++k) {
            int a=P.order[k];
            if (P.graph[i]&bit(a)) exclude|=contacts[a]|nb[contacts[a]];
            else if (P.graph[i]&P.graph[a]) dist2|=contacts[a];
            else distant|=bit(a);
        }
        int degree=popcount(P.graph[i]);
        for (Mask v:avail[max(0,2-degree)]) {
            if (v<lower || (v&(exclude|dist2))) continue;
            bool good=true;
            for (Mask p=distant; p; p&=p-1)
                if (popcount(v&contacts[first(p)])>1) { good=false; break; }
            if (!good) continue;
            contacts[i]=v;
            recurse(j+1,need&~v);
        }
    }

    void solve() {
        m=n;
        u=N-m;
        assert(u>=0 && u<=4+K);
        core=bit(m)-1;
        missing=(bit(N)-1)^core;
        low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])<3) low|=bit(i);
            far[i]=core&~(g[i]|bit(i));
            for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
        }
        if (popcount(low)>4-K+u*(m/3)) return;
        old.clear();
        bases.clear();
        for (int i=1; i<m; ++i) for (Mask p=g[i]&(bit(i)-1); p; p&=p-1) {
            int j=first(p);
            Mask z=g[i]&g[j];
            if (!z) old.push_back(bit(i)|bit(j));
            if (z&(bit(j)-1)) bases.push_back(bit(i)|bit(j)|z);
        }
        colourings.clear();
        visit(0,0);
        sets.clear();
        pack(0,core);
        for (auto& q:avail) q.clear();
        avail[0].push_back(0);
        for (Mask p:sets) {
            Mask z=0;
            for (Mask q=p; q; q&=q-1) z|=g[first(q)];
            nb[p]=z;
            for (int k=0; k<=2; ++k) if (popcount(p)>=k) avail[k].push_back(p);
        }
        for (const Pattern& h:shapes[u]) {
            curr=&h;
            fixed=old;
            for (int i=0; i<u; ++i) for (Mask q=h.graph[i]&(bit(i)-1); q; q&=q-1)
                fixed.push_back(bit(m+i)|bit(m+first(q)));
            for (Mask q=0; q<bit(u); ++q) {
                indep[q].clear();
                for (Mask p=q;; p=(p-1)&q) {
                    bool good=true;
                    for (Mask w=p; w; w&=w-1) if (h.graph[first(w)]&p) good=false;
                    if (good) indep[q].push_back(p<<m);
                    if (!p) break;
                }
            }
            recurse(0,low);
        }
    }

    void show() {
        for (int i=0; i<=4+K; ++i) if (count[i][0]) {
            cerr<<K<<" "<<N<<" "<<i;
            for (uint64_t v:count[i]) cerr<<" "<<v;
            cerr<<"\n";
        }
        cerr<<"joined";
        for (auto h:cat.stats) cerr<<" "<<h;
        cerr<<"\n";
    }
};
} // namespace

int main(int argc,char** argv) {
    assert(argc==4);
    K=stoi(argv[1]);
    N=stoi(argv[2]);
    assert((K==4 && N==15) || ((K==3 || K==4) && N==16));
    cat.read(argv[3]);
    static Search x;
    cerr<<"patterns";
    for (int u=0; u<=4+K; ++u) {
        patterns(u);
        cerr<<" "<<shapes[u].size();
    }
    cerr<<"\n";
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* p=s; *p;) {
            if (*p<=32) { ++p; continue; }
            assert(n<16 && *p>='0' && *p<='9');
            g[n++]=strtoul(p,&p,10);
        }
        if (n) {
            ++seen[n];
            if (n<=N && N-n<=4+K) x.solve();
        }
    }
    assert(feof(stdin));
    uint64_t expected[17]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,
                           7176,54227,488458};
    for (int i=3; i<=16; ++i) assert(seen[i]==expected[i]);
    x.show();
}
