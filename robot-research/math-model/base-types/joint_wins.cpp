// Simultaneous winners at three axes, 056r.
// Exact integer tests apart from a root estimate corrected by integer comparison.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

using Int = int64_t;
using Bits = uint64_t;
constexpr int scale = 1<<20, unit = 4096;
constexpr int single = 155524, twice = 234938;
constexpr int target[] = {490000,550000,590000,630000};
constexpr int depth = 8;
using Table = array<vector<Bits>,7>;

struct Angle {
    // t = tan(angle/2) in [i/D,(i+1)/D].
    int index, c,C,s,S;
    Angle(Int i, Int D) {
        Int j=i+1;
        index=D+i;
        c=scale*(D*D-j*j)/(D*D+j*j);
        C=(scale*(D*D-i*i)+D*D+i*i-1)/(D*D+i*i);
        s=scale*2*D*i/(D*D+i*i);
        S=(scale*2*D*j+D*D+j*j-1)/(D*D+j*j);
    }
};

Int near_zero(int u) { return u<0 ? u+1 : u; }
Int sq(Int v) { return v*v; }
Int low(int u,Int a,Int b) { return u*(u<0?b:a); }
Int high(int u,Int a,Int b) { return (u+1)*(u<0?a:b); }

struct Grid {
    int D,words;
    map<int,Table> memo;
    vector<Int> weight;

    explicit Grid(int d):D(d),words(d*d/16) {
        assert(d>=8 && d<=256);
        for(int u=-D;u<D;u++) for(int v=-D;v<D;v++) {
            Int n=D*D+sq(near_zero(u))+sq(near_zero(v));
            Int r=sqrt(n*sq(unit));
            while(sq(r)>n*sq(unit)) --r;
            assert(r>0 && sq(r)<=n*sq(unit));
            Int den=628318*n*r;
            __int128 num=(__int128)10000000*D*100000*unit*unit;
            weight.push_back((num+den-1)/den);
        }
    }

    Table& table(Angle a) {
        auto [it,inserted]=memo.try_emplace(a.index);
        auto &m=it->second;
        if(!inserted) return m;
        for(auto &row:m) row.resize(words);
        int cell=0;
        for(int u=-D;u<D;u++) for(int v=-D;v<D;v++,cell++) {
            auto mark=[&](int row){
                m[row][cell/64]|=Bits(1)<<(cell%64);
            };
            Int n=D*D+sq(near_zero(u))+sq(near_zero(v));
            auto candidate=[&](Int p){
                return p>0 && 3*sq(p)>=n*sq(scale);
            };
            // Pivot X=c*u+s*v. Rows 0,1 positive and 2,3 negative.
            Int l=low(u,a.c,a.C)+low(v,a.s,a.S);
            Int h=high(u,a.c,a.C)+high(v,a.s,a.S);
            for(int sign:{0,1}) {
                if(candidate(h)) {
                    if(l<=scale*D) mark(2*sign);
                    if(h>=scale*D) mark(2*sign+1);
                }
                Int z=l;
                l=-h;
                h=-z;
            }
            // Y=s+c*v and Z=c +/- s*u.
            if(candidate(D*a.S+high(v,a.c,a.C)) ||
               candidate(-D*a.s-low(v,a.c,a.C))) mark(4);
            for(int sign:{0,1}) {
                int w=sign ? -u-1 : u;
                if(candidate(D*a.C+high(w,a.s,a.S)) ||
                   candidate(-D*a.c-low(w,a.s,a.S))) mark(5+sign);
            }
        }
        return m;
    }

    Int cap(const vector<Bits>&a,const vector<Bits>&b,
            const vector<Bits>&c,Int limit) const {
        Int total=0;
        for(int i=0;i<words;i++)
            for(Bits u=a[i]&b[i]&c[i];u;u&=u-1) {
                total+=weight[i*64+__builtin_ctzll(u)];
                if(total>=limit) return limit;
            }
        return total;
    }
};

map<int,Grid> grids;
Int nodes[depth+1];
int best[4];

void visit(int x,int y,int z,int level,int sign) {
    // Cyclic order chosen with first angle smallest.
    if(x>y || x>z) return;
    int d=1<<level;
    Angle a[]={{x,d},{y,d},{z,d}};
    for(int i=0;i<3;i++)
        if(100LL*a[i].S*a[(i+1)%3].C<17*sq(scale))
            return; // the small-overlap estimate of 057m
    ++nodes[level];
    int D=max(8,d);
    auto& grid=grids.try_emplace(D,D).first->second;
    Int total=0, extra[3]={};
    for(int i=0;i<3;i++) {
        const auto& X=grid.table(a[i]);
        const auto& Y=grid.table(a[(i+1)%3]);
        const auto& Z=grid.table(a[(i+2)%3]);
        for(int j=0;j<4;j++) {
            Int fee=grid.cap(X[j],Y[4],Z[5+sign],Int(j%2?single:twice)*unit/2);
            total+=min(fee,Int(single)*unit/2);
            extra[i]+=max(Int(0),fee-Int(single)*unit/2);
        }
    }
    sort(extra,extra+3,greater<Int>());
    bool pass=true;
    int vals[4];
    for(int i=0;i<4;i++) {
        vals[i]=(total+unit-1)/unit;
        if(vals[i]>target[i]) pass=false;
        if(i<3) total+=extra[i];
    }
    if(pass) {
        for(int i=0;i<4;i++) best[i]=max(best[i],vals[i]);
        return;
    }
    if(level==depth) abort();
    for(int u:{0,1}) for(int v:{0,1}) for(int w:{0,1})
        visit(2*x+u,2*y+v,2*z+w,level+1,sign);
}

int main() {
    for(int s:{0,1}) visit(0,0,0,0,s);
    cout<<"Boxes";
    for(auto x:nodes) cout<<" "<<x;
    cout<<"\nBounds";
    for(int v:best) cout<<" "<<v;
    cout<<endl;
}
