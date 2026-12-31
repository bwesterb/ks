// 057zzbn. Input is low_degree_mates --list 17.
// Reuse the deletion recursion and distance-three sets of 057zzbj.
#define KS_FOUR_HELPERS
#include "four_sides.cpp"
#include <map>

namespace {
struct Row {
    int size,p,q;
    Mask marks,opposite;
    array<Mask,17> graph{};
};
map<Mask,vector<Row>> by[3];
Mask safe[32],dropedge[3][32],anybit[5],permute[5][5][32];
long long totals[3][3]{},attempts[2]{},triangles[2]{},squares[2]{};

// Bits 0,1 are centre bits. The other three index the extras.
// Safe words agree on the centres and use no common extra.
void prepare_cross() {
    for (int i=0; i<32; i++) {
        for (int j=0; j<5; j++) if (i&bit(j)) anybit[j]|=bit(i);
        for (int t=i&3; t<32; t+=4) {
            unsigned u=(i&t)>>2;
            if (!u) safe[i]|=bit(t);
            if (has_single_bit(u)) dropedge[first(u)][i]|=bit(t);
        }
        for (int j=0; j<5; j++) for (int k=0; k<5; k++) if (j!=k)
            permute[j][k][i]=((i>>j)&1)|(((i>>k)&1)<<1)|
                             (project(i,31^bit(j)^bit(k))<<2);
    }
}

bool feasible(Mask D) {
    for (int i=0; i<5; i++) {
        if (!(D&anybit[i])) return false;
        for (int j=0; j<i; j++) if (!(D&~(anybit[i]|anybit[j]))) return false;
    }
    Mask even=1,odd=0;
    for (Mask p=D; p; p&=p-1) {
        int i=first(p);
        Mask a=0,b=0;
        for (Mask q=even; q; q&=q-1) a|=bit(first(q)^i);
        if (a&bit(31)) return true;
        for (Mask q=odd; q; q&=q-1) b|=bit(first(q)^i);
        even|=b;
        odd|=a;
    }
    return false;
}

// c is the number of copies, u the number of uncovered centres.
// For c=1, i is the copy and j the original.
void inspect_cross(Mask R,Mask raw,int i,int j,int c,int u) {
    int a=popcount(R&(bit(i)-1)),b=popcount(R&(bit(j)-1));
    const auto& perm=permute[a][b];
    Mask T=0,D=~Mask(0);
    for (Mask p=raw; p; p&=p-1) {
        int w=perm[first(p)];
        T|=bit(w);
        D&=~safe[w];
    }
    if (!feasible(D)) return;
    for (int k=0; k<3; k++) {
        bool ok=false;
        for (Mask p=T; p; p&=p-1) if (dropedge[k][first(p)]&D) ok=true;
        if (!ok) return;
    }
    for (Mask p=all^bit(i)^bit(j); p; p&=p-1) {
        int v=first(p);
        if (!(ready&bit(v))) deletions(v);
        bool hit=false;
        for (Mask q:gone[v]) if (safe[perm[project(q,R)]]&D) {
            hit=true;
            break;
        }
        if (!hit) return;
    }
    if (!good_paths()) return;
    Row row{n,i,j,R,D};
    copy_n(g,n,row.graph.begin());
    by[c][T].push_back(row);
    ++totals[u][c];
}

// With no uncovered centre the five marks include all degree-two rays.
void choose_five(Mask R,Mask left,int count) {
    if (count) {
        while (popcount(left)>=count && consistent>=0) {
            int v=first(left);
            left&=left-1;
            choose_five(R|bit(v),left,count-1);
        }
        return;
    }
    Mask T=0;
    for (Mask s:colourings) {
        int x=project(s,R);
        if (!x) return;
        T|=bit(x);
    }
    for (Mask p=R; p; p&=p-1) {
        int i=first(p);
        for (Mask q=R^bit(i); q; q&=q-1) {
            int j=first(q);
            if (n<=16 && i<j) inspect_cross(R,T,i,j,0,0);
            if (low&bit(i)) {
                if (n<=17) inspect_cross(R,T,i,j,1,0);
                if (i<j && (low&bit(j)) && !(g[i]&bit(j))) inspect_cross(R,T,i,j,2,0);
            }
        }
    }
}

struct Partial { Mask marks; int first_centre,copies; };
vector<Partial> partials;

// The missing centres are appended to the covered graph. In
// particular they are included among free bits after a deletion.
void restore(int u,Mask y,Mask z,bool edge) {
    int start=n;
    g[n++]=y;
    if (u==2) {
        g[n++]=z;
        if (edge) {
            g[n-2]|=bit(n-1);
            g[n-1]|=bit(n-2);
        }
    }
    for (int i=start; i<n; i++) for (Mask s=g[i]&(bit(start)-1); s; s&=s-1)
        g[first(s)]|=bit(i);
    consistent=0;
    ready=0;
    all=bit(n)-1;
    Mask must=low&~(y|z),addmark=all^(bit(start)-1);
    for (auto [r,i,c]:partials) {
        if (must&~r) continue;
        if (c==1 && (y&bit(i))) continue;
        Mask T=0,R=r|addmark;
        for (Mask h:colourings) {
            Mask a=bit(project(h,R));
            if (!(h&y)) a|=a<<(1<<(5-u));
            if (u==2 && !(h&z)) a|=edge ? bit(project(h,R)+16) : a<<16;
            T|=a;
        }
        inspect_cross(R,T,i,n-1,c,u);
        if (consistent<0) break;
    }
    n=start;
    all=bit(n)-1;
    for (int i=0; i<n; i++) g[i]&=all;
}

void without(int u) {
    if (n<5-u || n>17-u || (u==2 && n>14)) return;
    partials.clear();
    auto choose=[&](auto&& self,Mask R,Mask q,int k)->void {
        if (!k) {
            for (Mask x:colourings) if (!(R&x)) return;
            if (u==2) partials.push_back({R,n,0});
            else for (Mask h=R; h; h&=h-1) {
                int i=first(h);
                if (n<=15) partials.push_back({R,i,0});
                if (low&bit(i)) partials.push_back({R,i,1});
            }
            return;
        }
        while (popcount(q)>=k) {
            int i=first(q);
            q&=q-1;
            self(self,R|bit(i),q,k-1);
        }
    };
    choose(choose,0,all,5-u);
    if (partials.empty()) return;
    sets.clear();
    pack(0,all);
    if (u==1) {
        for (Mask y:sets) restore(u,y,0,false);
    } else {
        sets.push_back(0);
        for (Mask y:sets) for (Mask z:sets) if (y<=z && popcount(y&z)<=1) {
            if (y && z) restore(u,y,z,false);
            if (!(y&z)) {
                bool ok=true;
                for (Mask t=y; t; t&=t-1) if (g[first(t)]&z) ok=false;
                if (ok) restore(u,y,z,true);
            }
        }
    }
}

void solve_cross() {
    all=bit(n)-1;
    low=ready=0;
    consistent=0;
    for (int i=0; i<n; i++) {
        if (popcount(g[i])<3) low|=bit(i);
        far[i]=all&~(g[i]|bit(i));
        for (Mask v=g[i]; v; v&=v-1) far[i]&=~g[first(v)];
    }
    original.clear();
    for (int i=1; i<n; i++) for (Mask v=g[i]&(bit(i)-1); v; v&=v-1) {
        int j=first(v);
        Mask z=g[i]&g[j]&(bit(j)-1);
        if (z) original.push_back(bit(i)|bit(j)|z);
    }
    bases=original;
    colourings.clear();
    visit(0,0);
    if (n>=5 && popcount(low)<=5 && popcount(low)>=n-16)
        choose_five(low,all^low,5-popcount(low));
    without(1);
    without(2);
}

using Order=array<int,3>;
void attach(const Row& r,int flip,const Order& perm,int start,Order& ends) {
    int idx[17];
    idx[r.p]=flip;
    idx[r.q]=1-flip;
    for (int i=0; i<r.size; i++) if (i!=r.p && i!=r.q) idx[i]=start++;
    int j=0;
    for (Mask s=r.marks^bit(r.p)^bit(r.q); s; s&=s-1)
        ends[perm[j++]]=idx[first(s)];
    for (int i=0; i<r.size; i++) for (Mask s=r.graph[i]; s; s&=s-1)
        g[idx[i]]|=bit(idx[first(s)]);
}

void test(const Row& a,const Row& b,int flip,const Order& perm,int c) {
    ++attempts[c];
    n=a.size+b.size-2;
    assert(n<=31);
    fill_n(g,n,0);
    Order x,y;
    attach(a,0,{0,1,2},2,x);
    attach(b,flip,perm,a.size,y);
    for (int i=0; i<3; i++) {
        g[x[i]]|=bit(y[i]);
        g[y[i]]|=bit(x[i]);
    }
    for (int i=0; i<3; i++) if (g[x[i]]&g[y[i]]) {
        ++triangles[c];
        return;
    }
    for (int i=0; i<n; i++) for (int j=0; j<i; j++) if (popcount(g[i]&g[j])>1) {
        ++squares[c];
        return;
    }
    assert(false);
}

void join(int c) {
    for (int flip=c; flip<2; flip++) {
        Order perm{0,1,2};
        do {
            for (const auto& [t,b]:by[2-c]) {
                Mask f=0;
                for (Mask s=t; s; s&=s-1) {
                    int i=first(s);
                    int v=((i&1)<<flip)|(((i>>1)&1)<<(1-flip));
                    for (int j=0; j<3; j++) if (i&bit(j+2)) v|=bit(perm[j]+2);
                    f|=bit(v);
                }
                for (const auto& [u,a]:by[c]) if (!(f&~a.front().opposite))
                    for (const auto& x:a) for (const auto& y:b)
                        if (x.size+y.size<=33 && (!c || x.size<=y.size)) test(x,y,flip,perm,c);
            }
        } while (next_permutation(perm.begin(),perm.end()));
    }
}
} // namespace

int main() {
    prepare_cross();
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* t=s; *t;) {
            if (*t<=32) { ++t; continue; }
            assert(n<17 && *t>='0' && *t<='9');
            g[n++]=strtoul(t,&t,10);
        }
        if (n) {
            ++seen[n];
            solve_cross();
        }
    }
    assert(feof(stdin));
    uint64_t expected[18]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,
                           7176,54227,488458,5231704};
    for (int i=3; i<=17; i++) assert(seen[i]==expected[i]);
    for (int u=0; u<=2; u++) for (int c=0; c<=2; c++) if (totals[u][c])
        cout<<u<<" uncovered "<<c<<" copies "<<totals[u][c]<<"\n";
    for (int c=0; c<=1; c++) {
        join(c);
        cout<<c<<" "<<attempts[c]<<" "<<triangles[c]<<" "<<squares[c]<<"\n";
    }
}
