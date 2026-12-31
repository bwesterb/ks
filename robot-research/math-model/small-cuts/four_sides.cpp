// 057zzbj. Enumerate necessary sides of a four-ray separator.
// Reuse the path tests and the recursion on unmet bases of 054d.
// The renamed unused entry point can give an implicit-return warning.
#define main unused_separation_main
#include "three_separation.cpp"
#undef main
#ifdef __BMI2__
#include <immintrin.h>
#endif

namespace {
int first(Mask x) { return countr_zero(x); }

// Project the selection x onto the marks in increasing vertex order.
int project(Mask x,Mask marks) {
#ifdef __BMI2__
    return _pext_u32(x,marks);
#else
    int t=0;
    for (int j=0; marks; marks&=marks-1, ++j)
        if (x&bit(first(marks))) t|=1<<j;
    return t;
#endif
}

constexpr int full_type=65535;
constexpr int singles=(1<<1)|(1<<2)|(1<<4)|(1<<8);
int possible[65536];
bool possible_three[256][256];

// Does T contain an odd number of words with binary sum 1111?
bool odd_cover(int T) {
    int even=1,odd=0;
    for (int p=T; p; p&=p-1) {
        int v=first(p),a=0,b=0;
        for (int q=even; q; q&=q-1) a|=bit(first(q)^v);
        if (a&bit(15)) return true;
        for (int q=odd; q; q&=q-1) b|=bit(first(q)^v);
        even|=b;
        odd|=a;
    }
    return false;
}

// Each mark can be selected and any two can be given zero.
bool universal(int T) {
    for (int i=0; i<4; i++) {
        bool hit=false;
        for (int p=T; p; p&=p-1) if (first(p)&bit(i)) hit=true;
        if (!hit) return false;
        for (int j=0; j<i; j++) {
            hit=false;
            for (int p=T; p; p&=p-1)
                if (!(first(p)&(bit(i)|bit(j)))) hit=true;
            if (!hit) return false;
        }
    }
    return odd_cover(T);
}

// 084d. A partition of the covered marks into three selections,
// or (with four covered) all four singleton selections.
bool partition_test(int T,int missing) {
    int U=0;
    for (int p=T; p; p&=p-1)
        if (!(first(p)&missing)) U|=bit(first(p));
    for (int p=U; p; p&=p-1) for (int q=p; q; q&=q-1) {
        int i=first(p),j=first(q);
        if (!(i&j) && (U&bit(15^missing^i^j))) return true;
    }
    return !missing && (T&singles)==singles;
}

void initialise() {
    // T is an upper bound on the opposite type. For each proposed
    // set of uncovered marks keep only words closed under dropping them.
    for (int T=0; T<=full_type; T++) if (universal(T)) {
        for (int m=0; m<16; m++) {
            int U=T;
            for (int p=m; p; p&=p-1) {
                int x=p&-p;
                for (int q=U; q; q&=q-1) {
                    int i=first(q);
                    if ((i&x) && !(U&bit(i^x))) U^=bit(i);
                }
            }
            if (universal(U) && partition_test(U,m)) possible[T]|=bit(m);
        }
    }
    for (int T=0; T<256; T++) for (int L=0; L<256; L++)
        possible_three[T][L]=!(T&~L) && (possible[(L*257)^T]&255);
}

struct Result { int type,marks,legal; };
vector<Result> records;
uint64_t output[19][4]{};
Mask all,low,ready,far[18];
vector<Mask> gone[18],original;
int consistent;

// When a covered vertex is deleted its mates may become uncovered.
// Include every independent way to choose the newly uncovered vertices.
void extend(Mask sel,Mask off,Mask todo,int start,vector<Mask>& out) {
    while (start<int(bases.size()) && (sel&bases[start])) ++start;
    if (start==int(bases.size())) {
        todo&=~off;
        out.push_back(sel);
        for (; todo; todo&=todo-1) {
            int i=first(todo);
            extend(sel|bit(i),off|g[i],todo&(todo-1),start,out);
        }
        return;
    }
    for (Mask q=bases[start]&~off; q; q&=q-1) {
        int i=first(q);
        extend(sel|bit(i),off|g[i],todo,start+1,out);
    }
}

void deletions(int i) {
    ready|=bit(i);
    auto& out=gone[i];
    out.clear();
    bases.clear();
    Mask free=all^bit(i);
    for (Mask z:original) if (!(z&bit(i))) {
        bases.push_back(z);
        free&=~z;
    }
    extend(0,0,free,0,out);
}

bool good_paths() {
    if (!consistent) consistent=paths<18>() ? 1 : -1;
    return consistent>0;
}

// A line lists the ray count, record count, all neighbour masks,
// then for each record the marked rays, type and legal words.
// In a run for u missing marks they are the last u vertices.
void emit(const Result* data,int count,int u) {
    output[n][u]+=count;
    cout<<n<<" "<<count;
    for (int i=0; i<n; i++) cout<<" "<<g[i];
    for (int i=0; i<count; i++) {
        auto [T,R,L]=data[i];
        cout<<" "<<R<<" "<<T<<" "<<L;
    }
    cout<<"\n";
}

template<int k> int legal_words(Mask R) {
    int legal=(1<<(1<<k))-1;
    for (Mask u=R; u; u&=u-1) {
        int i=first(u);
        if (!(g[i]&~R)) return 0;
        for (Mask v=g[i]&R&(bit(i)-1); v; v&=v-1) {
            int j=first(v);
            if (g[i]&g[j]&R) return 0;
            int p=project(bit(i)|bit(j),R);
            for (int a=((1<<k)-1)^p;; a=(a-1)&~p) {
                legal&=~bit(p|a);
                if (!a) break;
            }
        }
    }
    return legal;
}

void covered(Mask R) {
    int L=legal_words<4>(R);
    if (!L) return;
    for (Mask v=g[first(R)]; v; v&=v-1)
        if (!(R&~g[first(v)])) return;
    int T=0;
    for (Mask x:colourings) T|=bit(project(x,R));
    assert(!(T&~L));
    int need=L^T;
    if (!possible[need]) return;
    for (Mask v=all^R; v; v&=v-1) {
        int i=first(v);
        if (!(ready&bit(i))) deletions(i);
        bool hit=false;
        for (Mask x:gone[i]) if (need&bit(project(x,R))) {
            hit=true;
            break;
        }
        if (!hit) return;
    }
    if (good_paths()) records.push_back({T,int(R),L});
}

void choose(Mask R,Mask Q,int k) {
    if (!k) { covered(R); return; }
    while (popcount(Q)>=k && consistent>=0) {
        int i=first(Q);
        Q&=Q-1;
        choose(R|bit(i),Q,k-1);
    }
}

// Add u uncovered marked vertices with unmarked neighbours Y,Z,W.
// Pairs with another mark are deferred to the joining step.
template<int u> void candidate(Mask R,int L,int T,Mask Y,Mask Z=0,Mask W=0) {
    constexpr int k=4-u;
    auto choices=[&](Mask h) {
        int p=bit(project(h,R));
        if (!(Y&h)) p|=p<<(1<<k);
        if (u>=2 && !(Z&h)) p|=p<<(2<<k);
        if (u>=3 && !(W&h)) p|=p<<(4<<k);
        return p;
    };
    for (Mask h:colourings) T|=choices(h);
    assert(!(T&~L));
    int need=L^T;
    // The opposite side must cover these u marks. When u>=2
    // it must forbid 0000, so it leaves at most one mark uncovered.
    constexpr int options=u==1 ? 255 : u==2 ? 7 : 3;
    if (!(possible[need]&options)) return;
    for (Mask v=all^R; v; v&=v-1) {
        int i=first(v);
        if (!(ready&bit(i))) deletions(i);
        bool hit=false;
        for (Mask h:gone[i]) if (need&choices(h)) {
            hit=true;
            break;
        }
        if (!hit) return;
    }
    if (!good_paths()) return;
    g[n]=Y;
    if (u>=2) g[n+1]=Z;
    if (u>=3) g[n+2]=W;
    for (int i=n; i<n+u; i++)
        for (Mask v=g[i]; v; v&=v-1) g[first(v)]|=bit(i);
    n+=u;
    if (paths<18>()) {
        Result r{T,int(R|(bit(n)-bit(n-u))),L};
        emit(&r,1,u);
    }
    n-=u;
    for (int i=0; i<n; i++) g[i]&=all;
}

void one_mark(Mask R) {
    Mask y=low&~R;
    Mask a=all&~(R|y);
    for (Mask v=y; v; v&=v-1) {
        int i=first(v);
        if ((y&~bit(i))&~far[i]) return;
        a&=far[i];
    }
    int L=legal_words<3>(R);
    if (!L) return;
    int T=0;
    for (Mask h:colourings) T|=bit(project(h,R));
    if (!possible_three[T][L]) return;
    for (Mask v=g[first(R)]; v; v&=v-1) {
        int i=first(v);
        if (!(R&~g[i])) {
            if (y&bit(i)) return;
            a&=~bit(i);
        }
    }
    auto search=[&](auto&& self,Mask Y,Mask left)->void {
        if (Y) candidate<1>(R,L*257,T,Y);
        for (; left; left&=left-1) {
            int i=first(left);
            self(self,Y|bit(i),left&far[i]);
        }
    };
    search(search,y,a);
}

vector<Mask> sets,hits,available,zero;
void pack(Mask Y,Mask left) {
    if (Y) sets.push_back(Y);
    for (; left; left&=left-1) {
        int i=first(left);
        pack(Y|bit(i),left&far[i]);
    }
}

template<int u> void many_marks(Mask R) {
    int T=0;
    zero.clear();
    for (Mask h:colourings) {
        int q=project(h,R);
        T|=bit(q);
        if (!q) zero.push_back(h);
    }
    if (u==2 && (T==15 || popcount(unsigned(T))<3)) return;
    Mask must=low&~R;
    available.clear();
    hits.clear();
    for (Mask v:sets) if (!(v&R)) {
        available.push_back(v);
        if (all_of(zero.begin(),zero.end(),[&](Mask h){return v&h;}))
            hits.push_back(v);
    }
    // A hit is needed for each uncovered mark that is a
    // singleton on the opposite side.
    bool twice=u==3 || T==7;
    for (Mask y:hits) for (Mask z:twice?hits:available) {
        if (twice && y>z) continue;
        if (popcount(y&z)>1) continue;
        Mask b=must&~(y|z);
        if (u==2) {
            if (!b && !(g[first(R)]&g[first(R&(R-1))]&y&z))
                candidate<2>(R,full_type,T,y,z);
        } else {
            for (Mask w:available) {
                if ((b&~w) || (g[first(R)]&y&z&w)) continue;
                if (popcount(w&y)<=1 && popcount(w&z)<=1)
                    candidate<3>(R,full_type,T,y,z,w);
            }
        }
        if (consistent<0) return;
    }
}

void solve(int u) {
    if (n+u>18 || n+u<5) return;
    all=bit(n)-1;
    low=ready=0;
    consistent=0;
    for (int i=0; i<n; i++) {
        if (popcount(g[i])<3) low|=bit(i);
        if (!u) continue;
        far[i]=all&~(g[i]|bit(i));
        for (Mask v=g[i]; v; v&=v-1) far[i]&=~g[first(v)];
    }
    if (u==0 && popcount(low)>4) return;
    if (u==1 && popcount(low)>3+n/3) return;
    original.clear();
    for (int i=1; i<n; i++) for (Mask v=g[i]&(bit(i)-1); v; v&=v-1) {
        int j=first(v);
        Mask z=g[i]&g[j]&(bit(j)-1);
        if (z) original.push_back(bit(i)|bit(j)|z);
    }
    bases=original;
    colourings.clear();
    visit(0,0);
    if (!u) {
        records.clear();
        choose(low,all^low,4-popcount(low));
        if (!records.empty()) emit(records.data(),int(records.size()),0);
    } else if (u==1) {
        for (int i=2; i<n && consistent>=0; i++)
            for (int j=1; j<i; j++)
                for (int k=0; k<j; k++) one_mark(bit(i)|bit(j)|bit(k));
    } else {
        sets.clear();
        pack(0,all);
        for (int i=0; i<n && consistent>=0; i++) {
            if (u==3) many_marks<3>(bit(i));
            else for (int j=0; j<i && consistent>=0; j++)
                if (!(g[i]&bit(j))) many_marks<2>(bit(i)|bit(j));
        }
    }
}
} // namespace

#ifndef KS_FOUR_HELPERS
int main(int argc,char** argv) {
    assert(argc==2);
    int missing=stoi(argv[1]);
    assert(missing>=0 && missing<=3);
    initialise();
    char s[4096];
    while (fgets(s,sizeof s,stdin)) {
        n=0;
        for (char* t=s; *t;) {
            if (*t<=32) { ++t; continue; }
            assert(n<18 && *t>='0' && *t<='9');
            g[n++]=strtoul(t,&t,10);
        }
        if (n) {
            ++seen[n];
            solve(missing);
        }
    }
    assert(feof(stdin));
    uint64_t expected[19]={0,0,0,1,0,1,2,2,4,11,26,69,263,1279,
                           7176,54227,488458,5231704,67174715};
    for (int i=3; i<=18-missing; i++) assert(seen[i]==expected[i]);
    for (int i=5; i<=18; i++) if (output[i][missing])
        cerr<<i<<" "<<missing<<" "<<output[i][missing]<<"\n";
}
#endif
