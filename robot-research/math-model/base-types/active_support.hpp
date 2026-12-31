#ifndef KS_ACTIVE_SUPPORT_HPP
#define KS_ACTIVE_SUPPORT_HPP
// 056bc. Bound squared overlaps with a prescribed pole by minimal supports.
// Integer products and interval rounding are those of squared_intervals.hpp.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>

namespace support {
using Mask = unsigned;
using cosine::bit;
using cosine::number;
using cosine::One;
using cosine::Box;
using cosine::Interval;
using cosine::Wide;

struct Domains {
    Mask on[512], off[512], incident[24], closed[24];
    // The thresholds of 027h section 2, rounded upwards.
    static constexpr int up(int p,int q) {
        return int((Wide(p)*One+q-1)/q);
    }

    // Enumerate maximal independent sets. A vertex in past was already
    // tried at this level. At least one choice must cover the pivot.
    void visit(Mask chosen,Mask available,Mask past,Mask covered) {
        if(!available) {
            if(!past) {
                on[covered]|=chosen;
                off[covered]|=~chosen;
            }
            return;
        }
        int pivot=__builtin_ctz(available|past);
        Mask branch=available&closed[pivot];
        for(;branch;branch&=branch-1) {
            int i=__builtin_ctz(branch);
            visit(chosen|bit(i),available&~closed[i],past&~closed[i],
                  covered|incident[i]);
            available^=bit(i);
            past|=bit(i);
        }
    }

    bool restrict_box(int x,const Mask* g,Box& box) {
        Mask active=bit(x)-1-g[x];
        std::fill(incident,incident+x,0);
        std::fill(on,on+512,0);
        std::fill(off,off+512,0);
        Mask slots[512]{};
        int t=0;
        for(int a=0;a<x;a++) {
            closed[a]=g[a]|bit(a);
            for(Mask r=g[a]&(bit(a)-1);r;r&=r-1) {
                int b=__builtin_ctz(r);
                for(Mask e=g[a]&g[b]&(bit(b)-1);e;e&=e-1) {
                    int c=__builtin_ctz(e);
                    assert(t<9);
                    incident[a]|=bit(t);
                    incident[b]|=bit(t);
                    incident[c]|=bit(t);
                    slots[bit(t)]=bit(a)|bit(b)|bit(c);
                    ++t;
                }
            }
        }
        assert(t==9);
        visit(0,active,0,0);
        assert(!on[511]);
        for(int d=1;d<512;d*=2) for(int j=0;j<512;j+=2*d)
            for(int q=j;q<j+d;q++) {
                on[q]|=on[q+d];
                off[q]|=off[q+d];
            }
        Mask fail[10]{},force[10]{};
        for(int r=1;r<511;r++) {
            slots[r]=slots[r&(r-1)]|slots[r&-r];
            int i=__builtin_popcount(r);
            fail[i]|=active&~on[r];
            force[i]|=active&~off[r]&slots[r];
        }
        constexpr int cost[9]={0,0,up(1,9),up(1,5),up(279*279,250000),
            up(69*69,10000),up(49,64),up(31*31,33*33),up(1599*1599,1600*1600)};
        for(int i=1;i<=8;i++) {
            for(Mask s=fail[i];s;s&=s-1)
                if(!box[number(x,__builtin_ctz(s))].meet(0,cost[i])) return false;
            for(Mask s=force[i];s;s&=s-1)
                if(!box[number(x,__builtin_ctz(s))].meet(One-cost[i],One)) return false;
        }
        return true;
    }
};

struct Test {
    struct Triple { int i,j,k; };
    struct Pair { int i,j; };
    Domains domains;
    std::vector<Triple> paths, sums;
    std::vector<Pair> inequalities;
    int count, trials;

    // Apply all arithmetic constraints until the box stabilises or the
    // pass limit is reached. Early success needs an empty interval.
    bool contract(Box& b) const {
        Wide old=-1;
        for(int round=0;round<24;round++) {
            for(auto [i,j,k]:sums) {
                Interval& x=b[i];
                Interval& y=b[j];
                Interval& z=b[k];
                if(!x.meet(One-y.hi-z.hi,One-y.lo-z.lo) ||
                   !y.meet(One-x.hi-z.hi,One-x.lo-z.lo) ||
                   !z.meet(One-x.hi-y.hi,One-x.lo-y.lo)) return false;
            }
            for(auto [i,j]:inequalities)
                if(!b[i].meet(0,One-b[j].lo) || !b[j].meet(0,One-b[i].lo)) return false;
            for(auto [i,j,k]:paths)
                if(!cosine::product(b[i],b[j],b[k])) return false;
            Wide width=0;
            for(int i=0;i<count;i++) width+=b[i].hi-b[i].lo;
            if(width==old) break;
            old=width;
        }
        return true;
    }

    // Use up to three complete sweeps. Each bisection includes its midpoint
    // on both sides. A union of two possible boxes is enclosed by their hull.
    bool exclude(Box& box,int depth) {
        if(!contract(box)) return true;
        if(!depth || trials>6000) return false;
        int split=-1;
        Wide best=-1;
        for(int round=0;round<3;round++) {
            bool changed=false;
            split=-1;
            best=-1;
            for(int i=count-1;i>=0;i--) {
                int mid=(box[i].lo+box[i].hi)/2;
                if(mid<=box[i].lo || mid>=box[i].hi) continue;
                Box a=box,b=box;
                a[i].hi=b[i].lo=mid;
                ++trials;
                bool first=contract(a),second=contract(b);
                if(!first && !second) return true;
                if(!first || !second) {
                    box=first ? a : b;
                    changed=true;
                    continue;
                }
                Wide gain1=0,gain2=0;
                for(int j=0;j<count;j++) {
                    int lo=std::min(a[j].lo,b[j].lo);
                    int hi=std::max(a[j].hi,b[j].hi);
                    if(lo!=box[j].lo || hi!=box[j].hi) changed=true;
                    box[j]={lo,hi};
                    gain1+=(hi-lo)-(a[j].hi-a[j].lo);
                    gain2+=(hi-lo)-(b[j].hi-b[j].lo);
                }
                Wide score=gain1+gain2+std::min(gain1,gain2);
                if(score>best) {
                    best=score;
                    split=i;
                }
            }
            if(!changed || trials>6000) break;
        }
        if(split<0 || trials>6000) return false;
        int mid=(box[split].lo+box[split].hi)/2;
        if(mid<=box[split].lo || mid>=box[split].hi) return false;
        Box left=box;
        left[split].hi=mid;
        box[split].lo=mid;
        return exclude(left,depth-1) && exclude(box,depth-1);
    }

    bool refuted(int n,const Mask* g,int depth=5) {
        assert(n<=24);
        count=n*(n-1)/2;
        trials=0;
        paths.clear();
        sums.clear();
        inequalities.clear();
        Box box{};
        for(int a=0;a<n;a++) for(int b=0;b<a;b++)
            box[number(a,b)]={0,(g[a]&bit(b)) ? 0 : One};
        if(!domains.restrict_box(n-1,g,box)) return true;
        // Visit the pole first, since its intervals are already bounded.
        for(int a=n-1;a>=0;a--) for(Mask r=g[a]&(bit(a)-1);r;r&=r-1) {
            int b=__builtin_ctz(r);
            Mask common=g[a]&g[b];
            if(!common) for(int i=n-1;i>=0;i--) if(i!=a && i!=b)
                inequalities.push_back({number(a,i),number(b,i)});
            for(Mask z=common&(bit(b)-1);z;z&=z-1) {
                int c=__builtin_ctz(z);
                for(int i=n-1;i>=0;i--) if(i!=a && i!=b && i!=c)
                    sums.push_back({number(a,i),number(b,i),number(c,i)});
            }
            for(Mask s=g[a]&~common&~bit(b);s;s&=s-1)
                for(Mask t=g[b]&~common&~bit(a);t;t&=t-1) {
                    int p=__builtin_ctz(s),q=__builtin_ctz(t);
                    paths.push_back({number(p,b),number(a,q),number(p,q)});
                }
        }
        return exclude(box,depth);
    }
};
}
#endif
