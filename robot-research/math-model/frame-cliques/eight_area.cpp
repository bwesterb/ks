// Upper bounds for old and additional clashes in 057k.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif

using L = long long;
constexpr L unit=10000000000LL;
constexpr L cheap=650000000LL;
constexpr L pair_cap=311200000LL;
int leaves, interior;

struct Frame {
    L x[3][3];
    int old[8]{}, here[8]{};

    void read() {
        for(auto &r:x) for(auto &w:r) {
            assert(std::scanf("%lld",&w)==1 && std::abs(w)<=10000000);
        }
        int count;
        assert(std::scanf("%d",&count)==1 && count>=0 && count<=8);
        for(int i=0;i<8;i++) old[i]=here[i]=0;
        for(int k=0;k<count;k++) {
            int i,a,b;
            assert(std::scanf("%d%d%d",&i,&a,&b)==3);
            assert(i>=0 && i<8 && 0<=a && a<3 && 0<=b && b<3 && !old[i]);
            old[i]=1<<a;
            here[i]=1<<b;
        }
    }

    bool possible_contact(const Frame& g) const {
        // Two shared perpendiculars identify the same ray of both frames.
        for(int i=0;i<8;i++) for(int j=0;j<i;j++)
            if(old[i] && old[j] && old[i]==g.old[i] && old[j]==g.old[j] &&
               here[i]==here[j] && g.here[i]==g.here[j]) return false;
        for(auto &r:x) for(auto &s:g.x) {
            L d=0;
            for(int j=0;j<3;j++) d+=r[j]*s[j];
            if(std::abs(d)<=60000000) return true;
        }
        return false;
    }

    // Midpoint (n,u,v)/n in cyclic order, both variable coordinates
    // have radius 1/n. Return a mask of the possible winning slots.
    int wins(int axis,int n,int u,int v) const {
        L high[3], top=0;
        for(int i=0;i<3;i++) {
            L a=x[i][axis], b=x[i][(axis+1)%3], c=x[i][(axis+2)%3];
            L mid=std::abs(a*n+b*u+c*v);
            L rad=3*n+std::abs(b)+std::abs(c);
            top=std::max(top,mid-rad);
            high[i]=mid+rad;
        }
        int w=0;
        for(int i=0;i<3;i++) if(high[i]>=top) w|=1<<i;
        return w;
    }
} f[9];

L mass(int n,int u,int v) {
    auto sq=[](L a){return a*a;};
    L d=sq(n)+sq(std::max(std::abs(u)-1,0))+sq(std::max(std::abs(v)-1,0));
    // r = floor(sqrt(d)).
    L r=n, h=2*n;
    while(h-r>1) {
        L a=(h+r)/2;
        if(a*a<=d) r=a;
        else h=a;
    }
    L den=3141*d*r;
    return (unit*2000*n+den-1)/den;
}

L bound(bool extra,int axis,int n,int u,int v) {
    int w[9];
    for(int j=0;j<8+extra;j++) w[j]=f[j].wins(axis,n,u,v);
    bool possible=false, forced=false;
    for(int j=extra ? 8 : 1;j<8+extra;j++) for(int i=0;i<j;i++) {
        int a=f[j].old[i], b=f[j].here[i];
        possible |= (w[i]&a) && (w[j]&b);
        forced |= (w[i]==a && w[j]==b);
    }
    if(!possible) return 0;
    if(extra) {
        for(int j=1;j<8;j++) for(int i=0;i<j;i++)
            if(w[i]==f[j].old[i] && w[j]==f[j].here[i]) return 0;
    }
    // When the new clash is forced, we can overcharge its entire box.
    if(n==leaves || (forced && n>=interior)) return mass(n,u,v);
    L ans=0;
    for(int a:{-1,1}) for(int b:{-1,1}) ans+=bound(extra,axis,2*n,2*u+a,2*v+b);
    return ans;
}

L total(bool extra,int n) {
    leaves=n; interior=n/8;
    L ans=0;
    for(int axis=0;axis<3;axis++) ans+=bound(extra,axis,1,0,0);
    return ans;
}


struct High {
    L gain;
    Frame f;
};
std::vector<High> high;
L best;
int chosen[4];

// Test surplus on up to four expensive frames. A nonpositive increment
// stays nonpositive on adding more frames, so it can be skipped.
void choose(int i,int d,L gain) {
    best=std::max(best,gain);
    if(d==4) return;
    for(int k=i;k<int(high.size());k++) {
        L more=high[k].gain;
        for(int j=0;j<d;j++) if(!high[k].f.possible_contact(high[chosen[j]].f)) more-=pair_cap;
        if(more<=0) continue;
        chosen[d]=k;
        choose(k+1,d+1,gain+more);
    }
}

int main() {
    for(int i=0;i<8;i++) f[i].read();
    L initial=total(false,4096);
    std::printf("old %lld\n",initial);
    for(int group=0;group<3;group++) {
        int flag,count=0;
        L worst=0;
        while(true) {
            assert(std::scanf("%d",&flag)==1);
            if(!flag) break;
            f[8].read();
            ++count;
            L cost=unit;
            L threshold=group==2 ? cheap-18000000 : cheap;
            for(int n=128;n<=4096 && cost>threshold;n*=2)
                cost=std::min(cost,total(true,n));
            worst=std::max(worst,cost);
            if (group==2) assert(cost<=threshold);
            else if(cost>threshold) high.push_back(High{cost-cheap,f[8]});
        }
        std::printf("group %d count %d cost %lld high %d\n",group,count,worst,int(high.size()));
        assert(count==(group==0?1575:(group==1?774:240)));
    }
    choose(0,0,0);
    std::printf("gain %lld total %lld\n",best,initial+4*cheap+6*pair_cap+best);
    assert(initial+4*cheap+6*pair_cap+best<unit);
}
