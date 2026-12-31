// 057zzbo. The part A of size sixteen. Use the covered graph
// generator through 16 and the selection recursion of 057zzbj.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <fstream>
#include <map>
#include <numeric>
#include <set>

namespace {
struct Small {
    int m;
    array<int,5> labels{};
    array<Mask,15> graph{};
};

struct Catalogue {
    int K,len;
    map<Mask,vector<Small>> by;
    vector<Mask> maximal;
    uint64_t joined=0,no_triangle=0,no_square=0;

    void read(int bases_crossing,const char* file) {
        K=bases_crossing;
        len=7-K;
        ifstream f(file);
        int k;
        while (f>>k) {
            int m,u,x,y,z;
            Mask C,D;
            f>>m>>u>>C>>x>>y>>z>>D;
            assert(f && 3<=m && m<=15 && popcount(C)==k);
            Small b{m};
            for (int i=0; i<m; ++i) f>>b.graph[i];
            assert(f);
            if (k!=K) continue;

            // Permute the centres and the extra endpoints separately.
            array<int,5> idx{},perm{0,1,2,3,4};
            for (int i=0; i<K; ++i,C&=C-1) idx[i]=first(C);
            idx[K]=x;
            if (K==2) { idx[3]=y; idx[4]=z; }
            do {
                do {
                    Mask H=0;
                    for (Mask p=D; p; p&=p-1) {
                        int t=first(p),v=0;
                        for (int i=0; i<len; ++i) if (t&bit(i)) v|=bit(perm[i]);
                        H|=bit(v);
                    }
                    for (int i=0; i<len; ++i) b.labels[perm[i]]=idx[i];
                    by[H].push_back(b);
                } while (next_permutation(perm.begin()+K,perm.begin()+len));
            } while (next_permutation(perm.begin(),perm.begin()+K));
        }
        assert(f.eof() && !by.empty());
        for (const auto& [D,a]:by) {
            bool keep=true;
            for (const auto& [H,b]:by) if (D!=H && !(D&~H)) keep=false;
            if (keep) maximal.push_back(D);
        }
        cout<<"K "<<K<<" profiles "<<by.size()<<" maxima "<<maximal.size()<<"\n";
    }

    void combine(const array<int,5>& pos,const Small& b) {
        ++joined;
        int idx[15];
        fill_n(idx,b.m,-1);
        for (int i=0; i<K; ++i) idx[b.labels[i]]=pos[i];
        for (int i=0; i<b.m; ++i) if (idx[i]<0) {
            idx[i]=n;
            g[n++]=0;
        }
        assert(n==16+b.m && n<=31);
        for (int i=0; i<b.m; ++i) for (Mask q=b.graph[i]; q; q&=q-1)
            g[idx[i]]|=bit(idx[first(q)]);
        for (int i=K; i<len; ++i) {
            int x=idx[b.labels[i]],y=pos[i];
            g[x]|=bit(y);
            g[y]|=bit(x);
        }
        for (int i=K; i<len; ++i) if (g[idx[b.labels[i]]]&g[pos[i]]) return;
        for (int i=0; i<K; ++i) for (int j=0; j<i; ++j)
            if ((g[pos[i]]&bit(pos[j])) && (g[pos[i]]&g[pos[j]]&65535)) return;
        ++no_triangle;
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j)
            if (popcount(g[i]&g[j])>1) return;
        ++no_square;
        assert(!paths<31>());
    }

    void join(Mask Y,Mask T) {
        array<int,5> pos{};
        for (int j=0; j<K; ++j) pos[j]=16+j;
        for (int j=K; Y; Y&=Y-1,++j) pos[j]=first(Y);
        Mask save[19];
        copy_n(g,n,save);
        bool hit=false;
        for (const auto& [D,group]:by) if (!(T&~D)) {
            hit=true;
            for (const Small& b:group) {
                combine(pos,b);
                n=16+K;
                copy_n(save,n,g);
            }
        }
        assert(hit);
    }
};

// All graphs on the u uncovered rays, up to relabelling. The pairs
// covering the uncovered rays must fit among the K crossing bases.
struct Pattern {
    array<Mask,6> graph{},less{};
    array<int,6> order{};
};
vector<Pattern> shapes[7];

void patterns(int u,int K) {
    set<Mask> done;
    for (Mask mask=0; mask<bit(u*(u-1)/2); ++mask) if (!done.count(mask)) {
        Pattern P;
        auto& adj=P.graph;
        int k=0;
        for (int i=1; i<u; ++i) for (int j=0; j<i; ++j) {
            if (mask&bit(k)) {
                adj[i]|=bit(j);
                adj[j]|=bit(i);
            }
            ++k;
        }
        bool ok=true;
        for (int i=1; i<u; ++i) for (int j=0; j<i; ++j) {
            Mask z=adj[i]&adj[j];
            if (popcount(z)>1 || (z && (adj[i]&bit(j)))) ok=false;
        }
        if (!ok) continue;

        // Partition the uncovered vertices into singletons and edges.
        auto cover=[&](auto&& self,Mask left)->int {
            if (!left) return 0;
            int t=first(left);
            left&=left-1;
            int best=1+self(self,left);
            for (Mask q=left&adj[t]; q; q&=q-1)
                best=min(best,1+self(self,left^bit(first(q))));
            return best;
        };
        if (cover(cover,bit(u)-1)>K) continue;

        iota(P.order.begin(),P.order.end(),0);
        stable_sort(P.order.begin(),P.order.begin()+u,[&](int i,int j) {
            return popcount(adj[i])<popcount(adj[j]);
        });
        array<int,6> perm{0,1,2,3,4,5};
        do {
            Mask c=0;
            int t=0;
            for (int i=1; i<u; ++i) for (int j=0; j<i; ++j) {
                if (adj[perm[i]]&bit(perm[j])) c|=bit(t);
                ++t;
            }
            done.insert(c);
            // At the first vertex moved by any automorphism, require
            // the mask of old neighbours to be at most that of its image.
            if (c==mask) for (int j=0; j<u; ++j) {
                int i=P.order[j];
                if (perm[i]!=i) { P.less[perm[i]]|=bit(i); break; }
            }
        } while (next_permutation(perm.begin(),perm.begin()+u));
        shapes[u].push_back(P);
    }
}

struct Search {
    Catalogue data;
    int m,u,K;
    uint64_t graphs[7]{},passed[7]{};
    Mask core,missing;
    vector<Mask> avail[3];
    Mask nb[65536]{},contacts[6];
    const Pattern* curr;
    vector<Mask> old,fixed,edges,indep[64],whole;
    Mask ep[3],must;
    bool grown,checked,bad;
    uint64_t lower[65536]{},upper[65536]{};
    bool allowed[625]{};

    void init(int k,const char* file) {
        K=k;
        data.read(K,file);
        if (K==3) {
            for (Mask D:data.maximal) for (Mask p=D;; p=(p-1)&D) {
                lower[p]=1;
                if (!p) break;
            }
            return;
        }
        // Split a 32-bit type in two. Each table lists the indices
        // of maximal profiles containing that half.
        assert(data.maximal.size()<=64);
        int j=0;
        for (Mask D:data.maximal) {
            for (Mask p=D&65535;; p=(p-1)&D) {
                lower[p]|=uint64_t(1)<<j;
                if (!p) break;
            }
            Mask high=D>>16;
            for (Mask p=high;; p=(p-1)&high) {
                upper[p]|=uint64_t(1)<<j;
                if (!p) break;
            }

            // Before choosing extra endpoints, we know how many
            // of them this D forces at each centre pattern.
            int need[4];
            for (int c=0; c<4; ++c) {
                int t=7;
                bool present=false;
                for (Mask z=c; z<32; z+=4) if (D&bit(z)) {
                    present=true;
                    t&=z>>2;
                }
                need[c]=present ? popcount(Mask(t)) : 4;
            }
            for (int a=0; a<625; ++a) {
                bool ok=true;
                int b=a;
                for (int c=0; c<4; ++c,b/=5) if (b%5<need[c]) ok=false;
                if (ok) allowed[a]=true;
            }
            ++j;
        }
    }

    void add(Mask Y,Mask T) {
        if (!checked) {
            for (int i=0; i<u; ++i) {
                g[m+i]=(curr->graph[i]<<m)|contacts[i];
                for (Mask q=contacts[i]; q; q&=q-1) g[first(q)]|=bit(m+i);
            }
            n=16;
            bad=!paths<16>();
            checked=true;
        }
        if (bad) return;
        for (int j=0; j<K; ++j) {
            g[16+j]=ep[j];
            for (Mask q=ep[j]; q; q&=q-1) g[first(q)]|=bit(16+j);
        }
        n=16+K;
        if (paths<19>()) {
            ++passed[u];
            data.join(Y,T);
        }
        n=16;
        for (int i=0; i<16; ++i) g[i]&=65535;
    }

    // List all selections on A before the copies are added.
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

    // The t-th bit of the centre word is one exactly when
    // neither member of ep[t] is selected.
    void three_centres() {
        Mask a=ep[0],b=ep[1],c=ep[2];
        Mask Y=must ? must : core&~(a|b|c);
        if (!Y) return;
        Mask force[8];
        fill_n(force,8,Y);
        Mask used=0,empty=0;
        extend_all();
        for (Mask h:whole) {
            int j=int(!(h&a))+2*int(!(h&b))+4*int(!(h&c));
            used|=bit(j+8);
            force[j]&=h;
            if (!force[j]) empty|=bit(j);
            if (!lower[used|empty]) return;
        }
        // Every D is upward closed in its extra bit.
        for (Mask q=Y; q && !bad; q&=q-1) {
            Mask t=used,y=bit(first(q));
            for (Mask w=used>>8; w; w&=w-1)
                if (!(force[first(w)]&y)) t|=bit(first(w));
            if (lower[t]) add(y,t);
        }
    }

    void two_centres() {
        Mask a=ep[0],b=ep[1];
        if ((a&must)==a || (b&must)==b) return;
        Mask force[4]={65535,65535,65535,65535};
        extend_all();
        for (Mask h:whole) {
            int j=int(!(h&a))+2*int(!(h&b));
            force[j]&=h;
        }
        // Digit 4 means absent. Otherwise count common rays up to 3.
        int id=0;
        for (int j=3; j>=0; --j)
            id=5*id+(force[j]==65535 ? 4 : min(3,popcount(force[j])));
        if (!allowed[id]) return;

        auto sub=[&](auto&& self,Mask Y,Mask left,int q)->void {
            if (q) {
                while (popcount(left)>=q && !bad) {
                    int i=first(left);
                    left&=left-1;
                    self(self,Y|bit(i),left,q-1);
                }
                return;
            }
            if ((a&Y)==a || (b&Y)==b) return;
            Mask T=0;
            for (Mask h:whole) {
                int j=int(!(h&a))+2*int(!(h&b));
                T|=bit(j+4*project(h,Y));
                if (!(lower[T&65535]&upper[T>>16])) return;
            }
            add(Y,T);
        };
        sub(sub,must,65535^must,3-popcount(must));
    }

    void select_edges(int j,int start,Mask demand) {
        if (j==K) {
            assert(!demand);
            if (K==3) three_centres();
            else two_centres();
            return;
        }
        for (int i=start; i<=int(edges.size())-(K-j) && !bad; ++i) {
            Mask d=demand&~edges[i];
            if (popcount(d)>2*(K-j-1)) continue;
            ep[j]=edges[i];
            select_edges(j+1,i+1,d);
        }
    }

    void inspect(Mask y) {
        ++graphs[u];
        edges=fixed;
        for (int i=0; i<u; ++i) for (Mask q=contacts[i]; q; q&=q-1)
            edges.push_back(bit(m+i)|bit(first(q)));
        grown=checked=bad=false;
        must=y;
        select_edges(0,0,missing);
        if (checked) {
            n=m;
            for (int i=0; i<n; ++i) g[i]&=core;
        }
    }

    // Attach the uncovered vertices. Need tracks covered vertices
    // still of degree two, small tracks uncovered ones of degree one.
    void recurse(int j,Mask need,Mask small,int room) {
        assert(j<=u && u<=6 && room>=0);
        if (popcount(need)>(u-j)*(m/3)+room) return;
        if (j==u) { inspect(need|small); return; }
        auto& P=*curr;
        int i=P.order[j];
        Mask lo=0;
        for (Mask q=P.less[i]; q; q&=q-1) lo=max(lo,contacts[first(q)]);
        Mask exclude=0,dist2=0,other=0;
        for (int k=0; k<j; ++k) {
            int a=P.order[k];
            if (P.graph[i]&bit(a)) exclude|=contacts[a]|nb[contacts[a]];
            else if (P.graph[i]&P.graph[a]) dist2|=contacts[a];
            else other|=bit(a);
        }
        int target=K==3 || !room ? 2 : 1,degree=popcount(P.graph[i]);
        for (Mask v:avail[max(0,target-degree)]) {
            if (v<lo || (v&(exclude|dist2))) continue;
            bool good=true;
            for (Mask p=other; p; p&=p-1)
                if (popcount(v&contacts[first(p)])>1) { good=false; break; }
            if (!good) continue;
            contacts[i]=v;
            bool mark=degree+popcount(v)==1;
            recurse(j+1,need&~v,small|(mark ? bit(m+i) : 0),room-int(mark));
        }
    }

    void solve() {
        m=n;
        u=16-m;
        if (u>2*K) return;
        core=bit(m)-1;
        missing=65535^core;
        low=0;
        for (int i=0; i<n; ++i) {
            if (popcount(g[i])<3) low|=bit(i);
            far[i]=core&~(g[i]|bit(i));
            for (Mask q=g[i]; q; q&=q-1) far[i]&=~g[first(q)];
        }
        if (popcount(low)>7-2*K+u*(m/3)) return;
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
            recurse(0,low,0,7-2*K);
        }
    }

    void show() {
        for (int i=0; i<=2*K; ++i)
            cout<<i<<" "<<shapes[i].size()<<" "<<graphs[i]<<" "<<passed[i]<<"\n";
        cout<<"joins "<<data.joined<<" "<<data.no_triangle<<" "<<data.no_square<<"\n";
    }
};
} // namespace

int main(int argc,char** argv) {
    assert(argc==3);
    int k=stoi(argv[1]);
    assert(k==2 || k==3);
    static Search x;
    x.init(k,argv[2]);
    for (int u=0; u<=2*k; ++u) patterns(u,k);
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
            x.solve();
        }
    }
    assert(feof(stdin));
    uint64_t expected[17]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,7176,54227,488458};
    for (int i=3; i<=16; ++i) assert(seen[i]==expected[i]);
    x.show();
}
