// 057zzbu. Join B records with A records read on standard input.
// Arguments BFILE MAX_B, where MAX_B is 15 when A has order 18.
#include "two_crossing.hpp"

namespace {
W reverse16(W v) {
    v=((v&0x5555555555555555LL)<<1)|((v>>1)&0x5555555555555555LL);
    v=((v&0x3333333333333333LL)<<2)|((v>>2)&0x3333333333333333LL);
    v=((v&0x0f0f0f0f0f0f0f0fLL)<<4)|((v>>4)&0x0f0f0f0f0f0f0f0fLL);
    return ((v&0x00ff00ff00ff00ffLL)<<8)|((v>>8)&0x00ff00ff00ff00ffLL);
}
W swap_centres(W t) {
    return (t&0xffff00000000ffffLL)|((t&0xffff0000LL)<<16)|((t>>16)&0xffff0000LL);
}
struct Body {
    int n; Mask g[18];
    unsigned char dist[18][18];
    void prep() {
        for (int i=0; i<n; ++i) {
            Mask z=bit(i);
            memset(dist[i],5, n);
            dist[i][i]=0;
            for (int j=1; j<=4; j++) {
                Mask t=z;
                for (; t; t&=t-1) z|=g[first(t)];
                for (Mask q=z; q; q&=q-1) if (dist[i][first(q)]==5) dist[i][first(q)]=j;
            }
        }
    }
    // Fifteen pair distances as in 057zzbt.
    W pattern(const Slots& a, bool left) const {
        W t=0; int shift=0;
        for (int i=1; i<6; i++) for (int j=0; j<i; j++) {
            int threshold=5-(i>=2)-(j>=2);
            int d=dist[a[i]][a[j]];
            if (d<threshold) {
                if (left) t|=flag(shift+threshold-d-1);
                else t|=W(bit(threshold)-bit(d))<<shift;
            }
            shift+=threshold;
        }
        return t;
    }
};
struct R{W metric; int index; Slots a;};
struct Group{W t; vector<R> rows;};
int k, max_b;
// Group B by upward-closed type. For each of four centre words
// and 168 possible bounds store the bitset of admissible groups.
struct Packed {
    int code[65536]{}, total=0;
    vector<W> mat[4][168];
    unordered_map<W, int> index;
    vector<Group> gr;
    unordered_map<W, vector<int>> cache;
    struct Match{array<int,6> order; const vector<int>* p;};
    unordered_map<W, vector<Match>> orderings;
    W stats[12]{};
    Packed() {
        for (int t=0; t<65536; t++) {
            unsigned q=t;
            for (unsigned v=0; v<4; v++) {
                unsigned p=bit(v);
                unsigned mask=65535/(bit(p)+1);
                q|=(q&mask)<<p;
            }
            if (q==unsigned(t)) code[t]=total++;
        }
        assert(total==168);
    }
    void insert(W t, R r) {
        auto [it, add]=index.try_emplace(t, gr.size());
        for (int j=0; j<4; j++) assert(code[(t>>(16*j))&65535]||!((t>>(16*j))&65535));
        if (add) gr.push_back({t,{}});
        gr[it->second].rows.push_back(r);
    }
    void prepare() {
        for (int t=0; t<65536; t++) {
            if (!code[t]&&t) continue;
            for (int j=0; j<4; j++) {
                auto&v=mat[j][code[t]]; v.resize((gr.size()+63)/64);
                for (int q=0; q<int(gr.size()); q++) if (!((gr[q].t>>(16*j))&65535&~t)) v[q/64]|=flag(q%64);
            }
        }
        W rows=0;
        for (auto&r:gr) rows+=r.rows.size();
        cerr<<"B groups "<<gr.size()<<" rows "<<rows<<"\n";
    }
    const vector<int>* list(W t) {
        auto [it, add]=cache.try_emplace(t);
        if (add) {
            // Complement on each four-bit argument, then Boolean complement.
            W d=~reverse16(t); auto&a=it->second;
            const vector<W>*v[4];
            for (int j=0; j<4; j++) {
                int s=(d>>(16*j))&65535;
                assert(code[s]||!s);
                v[j]=&mat[j][code[s]];
            }
            for (int i=0; i<int(v[0]->size()); i++) {
                W r=(*v[0])[i]&(*v[1])[i]&(*v[2])[i]&(*v[3])[i];
                for (; r; r&=r-1) a.push_back(i*64+countr_zero(r));
            }
        }
        return &it->second;
    }
    const vector<Match>& orders(W t) {
        auto [it, add]=orderings.try_emplace(t);
        if (add) {
            array<int,6> a{0,1,2,3,4,5};
            do {
                W v=0;
                for (W q=t; q; q&=q-1) {
                    int i=countr_zero(q), j=i&48;
                    for (int s=2; s<6; s++) j|=(i>>(a[s]-2)&1)<<(s-2);
                    v|=flag(j);
                }
                const auto* u=list(v);
                if (!u->empty()) it->second.push_back({a, u});
                if (k==2) {
                    swap(a[0], a[1]);
                    u=list(swap_centres(v));
                    if (!u->empty()) it->second.push_back({a, u});
                    swap(a[0], a[1]);
                }
            }while (next_permutation(a.begin()+2, a.end()));
        }
        return it->second;
    }
    void show() {
        cerr<<"types "<<orderings.size()<<" cache "<<cache.size()<<" ";for (auto s:stats)cerr<<s<<" ";cerr<<" t="<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
};
Packed one, two;
struct PackedBody{int n; Mask g[16];};
vector<PackedBody> old;

void assemble(Packed& p, const Body&a, const Slots&pos, R r) {
    auto& b=old[r.index];
    if (a.n+b.n>33||(k==1&&b.n>a.n)) return;
    ++p.stats[5];

    int image[16]; fill_n(image, b.n,-1);
    n=a.n; copy_n(a.g, n, g);
    for (int i=0; i<2; i++) image[r.a[i]]=pos[i];
    for (int i=0; i<b.n; i++) if (image[i]<0) {image[i]=n; g[n++]=0;}
    assert(n==a.n+b.n-2&&n<=31);
    for (int i=0; i<b.n; i++) for (Mask q=b.g[i]; q; q&=q-1) g[image[i]]|=bit(image[first(q)]);
    for (int i=2; i<6; i++) {
        int x=pos[i], y=image[r.a[i]];
        if (x==y||g[x]&bit(y)) return;
        g[x]|=bit(y); g[y]|=bit(x);
    }
    for (int i=2; i<6; i++) if (g[pos[i]]&g[image[r.a[i]]]) return;
    ++p.stats[6];
    for (int i=0; i<n; ++i) for (int j=0; j<i; j++) if (popcount(g[i]&g[j])>1) return;
    ++p.stats[7];
    if (!paths<31>()) return;
    ++p.stats[8];
    cosine::Test t;
    if (t.refuted(n, g,8)) return;
    ++p.stats[9];
    cout<<n<<" "<<k<<" "<<a.n;for (int i=0;i<n;i++)cout<<" "<<g[i];cout<<endl;
}
void probe(Packed& p, const Body& a, W t, Slots y) {
    ++p.stats[0];
    for (auto& q:p.orders(t)) {
        ++p.stats[1];
        Slots v{};
        for (int i=0; i<6; i++) v[i]=y[q.order[i]];
        W block=a.pattern(v, true);
        for (auto j:*q.p) {
            ++p.stats[2];
            auto& g=p.gr[j];
            p.stats[3]+=g.rows.size();
            for (auto&r:g.rows) if (!(r.metric&block)) {
                ++p.stats[4]; assemble(p, a, v, r);
            }
        }
    }
    if (p.stats[0]%500000==0) p.show();
}
void readfile(FILE* f, bool left) {
    Body b; vector<Raw> rows;
    while (fread(&b.n,4,1, f)) {
        int h;
        assert(b.n<=18&&b.n>=3&&fread(&h,4,1, f)&&h>0);
        assert(fread(b.g,4, b.n, f)==size_t(b.n));
        b.prep();
        rows.resize(h);
        assert(fread(rows.data(), sizeof(Raw), h, f)==size_t(h));
        if (left&&b.n==18) assert(max_b==15);
        int id=old.size();
        if (!left) {
            assert(b.n<=16); if (b.n>max_b) continue;
            PackedBody q{b.n,{}}; copy_n(b.g, b.n, q.g); old.push_back(q);
        }
        for (const auto& row:rows) {
            int m=row.forms;
            W t=row.t; Slots y=row.slot;
            // In the mixed case the first centre is a copy on A, the second on B.
            if (!left) {
                W w=b.pattern(y, false);
                if (m&1) two.insert(t,{w, id, y});
                if (m&4) one.insert(t,{w, id, y});
                if (m&2) {
                    swap(y[0], y[1]);
                    one.insert(swap_centres(t),{b.pattern(y, false), id, y});
                }
            } else {
                Mask z=0; for (int i:y) z|=bit(i);
                if (popcount(z)<5) continue;
                k=2; if (m&8) probe(two, b, t, y);
                k=1; if (m&2) probe(one, b, t, y);
                if (m&4) {swap(y[0], y[1]); probe(one, b, swap_centres(t), y);}
            }
        }
    }
    assert(feof(f));
}
}
int main(int argc, char**argv) {
    assert(argc==3); max_b=atoi(argv[2]); assert(max_b==15||max_b==16);
    FILE*f=fopen(argv[1],"r");assert(f);readfile(f,false);fclose(f);
    cerr<<"stored "<<old.size()<<" graphs\n";one.prepare();two.prepare();
    readfile(stdin, true);
    one.show(); two.show();
}
