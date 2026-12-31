// Upper bounds for old and additional clashes in 057n.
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
constexpr L cheap=623000000LL,discount=120000000LL;
int which;
int leaves, interior;

struct Frame {
    L x[3][3];
    int old[7]{}, here[7]{};

    void read() {
        for(auto &r:x) for(auto &w:r) {
            assert(std::scanf("%lld",&w)==1 && std::abs(w)<=10000000);
        }
        int count;
        assert(std::scanf("%d",&count)==1 && count>=0 && count<=7);
        for(int i=0;i<7;i++) old[i]=here[i]=0;
        for(int k=0;k<count;k++) {
            int i,a,b;
            assert(std::scanf("%d%d%d",&i,&a,&b)==3);
            assert(i>=0 && i<7 && 0<=a && a<3 && 0<=b && b<3 && !old[i]);
            old[i]=1<<a;
            here[i]=1<<b;
        }
    }

    // Only pairs with all nine products certainly nonzero earn this rebate.
    L saving(const Frame& g) const {
        for(auto &r:x)for(auto &s:g.x) {
            L d=0;
            for(int j=0;j<3;j++) d+=r[j]*s[j];
            if(std::abs(d)<=60000000) return 0;
        }
        return discount;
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
} f[8];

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

L bound(int extra,int axis,int n,int u,int v) {
    int w[8];
    for(int j=0;j<7+(extra==1);j++) w[j]=f[j].wins(axis,n,u,v);
    bool possible=false, forced=false;
    for(int j=extra ? 7 : 1;j<7+(extra==1);j++) for(int i=0;i<j;i++) {
        int a=f[j].old[i], b=f[j].here[i];
        possible |= (w[i]&a) && (w[j]&b);
        forced |= (w[i]==a && w[j]==b);
    }
    if(extra==2) {
        int p[3];
        p[axis]=n; p[(axis+1)%3]=std::abs(u); p[(axis+2)%3]=std::abs(v);
        auto lo=[&](int i){int t=std::max(0,p[i]-(axis!=i));return t*t;};
        auto hi=[&](int i){int t=p[i]+(axis!=i);return t*t;};
        possible=((w[5]&1)||(w[6]&1)) && lo(2)<=hi(0)+hi(1);
        forced=(w[5]==1||w[6]==1) && hi(2)<=lo(0)+lo(1);
    }
    if(!possible) return 0;
    if(extra) {
        for(int j=1;j<7;j++) for(int i=0;i<j;i++)
            if(w[i]==f[j].old[i] && w[j]==f[j].here[i]) return 0;
    }
    // When the new clash is forced, we can overcharge its entire box.
    if(n==leaves || (forced && n>=interior)) return mass(n,u,v);
    L ans=0;
    for(int a:{-1,1}) for(int b:{-1,1}) ans+=bound(extra,axis,2*n,2*u+a,2*v+b);
    return ans;
}

L total(int extra,int n) {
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
L lower_mass(int n,int u,int v) {
    auto sq=[](L a){return a*a;};
    L d=sq(n)+sq(std::abs(u)+1)+sq(std::abs(v)+1);
    L r=n, h=2*n;
    while(h-r>1) {
        L a=(h+r)/2;
        if(a*a<=d) r=a;
        else h=a;
    }
    return unit*2000*n/(3142*d*h);
}

L joint(const Frame& x,const Frame& y,int axis,int n,int u,int v) {
    int w[7];
    for(int j=0;j<7;j++) w[j]=f[j].wins(axis,n,u,v);
    bool definite=true;
    for(auto g:{&x,&y}) {
        int z=g->wins(axis,n,u,v);
        bool possible=false,forced=false;
        for(int i=0;i<7;i++) {
            possible|=(g->old[i]&w[i]) && (g->here[i]&z);
            forced|=g->old[i]==w[i] && g->here[i]==z;
        }
        if(!possible)return 0;
        definite&=forced;
    }
    for(int j=1;j<7;j++)for(int i=0;i<j;i++) {
        if(w[i]==f[j].old[i] && w[j]==f[j].here[i]) return 0;
        if((w[i]&f[j].old[i]) && (w[j]&f[j].here[i])) definite=false;
    }
    if(definite && n>=64) return lower_mass(n,u,v);
    if(n==512) return 0;
    L ans=0;
    for(int a:{-1,1})for(int b:{-1,1}) ans+=joint(x,y,axis,2*n,2*u+a,2*v+b);
    return ans;
}

L overlap[256][256];
L intersect_cost(int i,int j) {
    assert(i<256 && j<256);
    L& value=overlap[i][j];
    if(!value) {
        value=1;
        for(int axis=0;axis<3;axis++) value+=joint(high[i].f,high[j].f,axis,1,0,0);
    }
    return value-1;
}

L best=0;
int chosen[5];

// The overlap charge is the largest certified intersection with
// any earlier chosen frame. A nonpositive increment can be omitted
// since removing the frame can only increase later increments.
void choose(int i,int d,L gain) {
    best=std::max(best,gain);
    if(d==5) return;
    for(int k=i;k<int(high.size());k++) {
        L more=high[k].gain;
        for(int j=0;j<d;j++) {
            more-=high[k].f.saving(high[chosen[j]].f);
        }
        L penalty=0;
        for(int j=0;j<d && more>penalty;j++) penalty=std::max(penalty,intersect_cost(k,chosen[j]));
        more-=penalty;
        if(more<=0) continue;
        chosen[d]=k;
        choose(k+1,d+1,gain+more);
    }
}

int main() {
    assert(std::scanf("%d",&which)==1 && which>=0 && which<=2);
    for(int i=0;i<7;i++) f[i].read();
    L initial=total(0,4096);
    if(!which) {
        L special=total(2,4096);
        std::printf("x %lld\n",special);
        assert(special<=81000000);
    }
    std::printf("old %lld\n",initial);
    for(int group=0;group<3;group++) {
        int flag,count=0;
        L worst[3]={};
        while(true) {
            assert(std::scanf("%d",&flag)==1);
            if(!flag) break;
            int h;
            assert(std::scanf("%d",&h)==1 && h>=0 && h<=2);
            f[7].read();
            ++count;
            L cost=unit;
            L price=cheap-(which ? discount*h : 0);
            L threshold=group==2 ? price-18000000 : price;
            for(int n=128;n<=4096 && cost>threshold;n*=2)
                cost=std::min(cost,total(true,n));
            worst[h]=std::max(worst[h],cost);
            if(group==2) assert(cost<=threshold);
            else if(cost>threshold) high.push_back(High{cost-price,f[7]});
        }
        std::printf("group %d count %d cost %lld %lld %lld high %d\n",group,count,worst[0],worst[1],worst[2],int(high.size()));
    }
    choose(0,0,0);
    L ans=initial+5*cheap+2840750000LL+best-(which?2*discount:0);
    std::printf("gain %lld total %lld\n",best,ans);
    assert(ans<unit);
}
