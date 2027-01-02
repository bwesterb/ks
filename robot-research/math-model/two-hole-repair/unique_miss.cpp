// 107zzq. Last incidence pattern for a unique miss.
#include "even-bases/frame_profile.hpp"
using Mask=U;
using Graph=array<Mask,28>;
int first(Mask x){return fst(x);}
#include "linear.hpp"

long long diagrams=0,signs=0,nodes=0,term=0;

void match(Graph& h,U avail,int skipped){
    ++nodes;
    if(cnt(avail)==skipped){
        if(avail&1)return;
        ++term;
        return;
    }
    int best=-1,score=100;
    U cand=0;
    for(U t=avail;t;t&=t-1){
        int i=fst(t);U close=h[i]|bit(i);
        for(int d=0;d<2;d++){
            U z=close;
            for(;z;z&=z-1)close|=h[fst(z)];
        }
        U c=avail&~close;
        int cost=cnt(c)+(i==0?0:4);
        if(cost<score){score=cost;best=i;cand=c;}
    }
    if(skipped&&best!=0)match(h,avail^bit(best),skipped-1);
    for(U p=cand;p;p&=p-1){
        int j=fst(p);
        h[best]|=bit(j);h[j]|=bit(best);
        if(Linear().reduce(h,28))match(h,avail^bit(best)^bit(j),skipped);
        h[best]^=bit(j);h[j]^=bit(best);
    }
}
void test(const Node& z){
    assert(z.used==28);
    ++diagrams;
    Graph h{};
    for(int i=1;i<28;i++)for(int j=0;j<i;j++)if(z.rays[i]&z.rays[j]){
        h[i]|=bit(j);h[j]|=bit(i);
    }
    if(!Linear().reduce(h,28))return;
    ++signs;
    match(h,(bit(28)-1)^6,4);
}

constexpr int T=19;
Set partial,leaf;
void ordinary(const Node& z){
    U a=z.available(T);
    if(!a){
        if(leaf.size()==2000000)leaf.clear();
        if(leaf.insert(key(z.g,T,1)).second)test(z);
        return;
    }
    int best=-1,score=10000;
    U cand=0;
    for(U t=a;t;t&=t-1){
        int i=fst(t);
        U c=z.far(i)&a;
        if(cnt(c)<z.room[i])return;
        int cost=100*(cnt(c)-z.room[i])-10*(z.g[i]!=0)-5*(i==0)-z.room[i];
        if(cost<score){score=cost;best=i;cand=c;}
    }
    if(z.used<22){
        if(partial.size()>=750000)partial.clear();
        if(!partial.insert(key(z.g,T,1)).second)return;
    }
    auto fill=[&](auto&& self,const Node& r,U c)->void{
        if(!r.room[best]){ordinary(r);return;}
        bool isolated=false;
        while(cnt(c)>=r.room[best]){
            int j=fst(c);
            c^=bit(j);
            if(!r.g[j]&&j!=0&&exchange(isolated,true))continue;
            Node o=r;
            o.add(bit(best)|bit(j));
            self(self,o,c&o.far(best));
        }
    };
    fill(fill,z,cand);
}
int main(){
    // Ray 0 is private. Rays 1 and 2 have multiplicity three.
    // Their seven basis occurrences are in distinct bases.
    Node z;
    z.add(1);
    z.add(14);
    z.add(112);
    ordinary(z);
    cerr<<diagrams<<' '<<signs<<' '<<nodes<<' '<<term<<'\n';
    assert(diagrams==601765&&signs==22433&&nodes==126457&&!term);
}
