// Connected exterior components in the final case of 049zze.
// Run with signed overflow checks enabled. Input from two_yu_dense.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using I=std::int64_t;
using U=std::uint64_t;
using K=unsigned __int128;
using std::countr_zero;
using std::popcount;
constexpr U bit(int i){return U(1)<<i;}

struct Number {
    I a,b;
    bool zero() const {return !a&&!b;}
};
Number operator+(Number x,Number y){return {x.a+y.a,x.b+y.b};}
Number operator-(Number x,Number y){return {x.a-y.a,x.b-y.b};}
Number operator*(Number x,Number y){return {x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a};}

struct Ray {
    Number v[3];
    bool edge(const Ray& r) const {
        return (v[0]*r.v[0]+v[1]*r.v[1]+v[2]*r.v[2]).zero();
    }
    bool same(const Ray& r) const {
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            if(!(v[i]*r.v[j]-v[j]*r.v[i]).zero())return false;
        }
        return true;
    }
    Ray cross(const Ray& r) const {
        Ray p;
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3;
            p.v[i]=v[j]*r.v[k]-v[k]*r.v[j];
        }
        U g=0;
        for(Number x:p.v)for(I y:{x.a,x.b}){
            U z=y<0?U(-y):U(y);
            if(g!=1)g=std::gcd(g,z);
        }
        assert(g);
        if(g>1)for(auto& x:p.v){x.a/=I(g);x.b/=I(g);}
        return p;
    }
};
Ray read_ray(){
    Ray x;
    for(auto& q:x.v)std::cin>>q.a>>q.b;
    assert(std::cin && !x.edge(x));
    return x;
}

struct Search {
    int n,m,d,budget,body[4];
    Ray Q[64],V[8];
    U S[8],old_support[64];
    K all,ones[64]{};
    std::set<K> masks[5];
    long long entered[5]{},tried[5]{},tested[5]{};
    int len=0,cost=0,used=0;

    // New rays may be given at any scale over Q[sqrt(2)].
    U support(Ray x) const {
        U b=0;
        for(int i=0;i<n;++i)if(x.edge(Q[i]))b|=bit(i);
        return b;
    }
    bool append(Ray x,U s) {
        assert(len<8 && !x.edge(x));
        for(U t=s;t;t&=t-1)assert(!(old_support[countr_zero(t)]&s));
        for(int i=0;i<len;++i)if(x.same(V[i]))return false;
        V[len]=x;S[len]=s;++len;
        return true;
    }
    // Unit p=-1 is an individual. A unit p>=0 is a pair at body[p].
    // The first ray x is known exterior to Q. Its mate is therefore
    // exterior too, since every edge of Q has its normal in Q.
    bool put(int p,Ray x,U s){
        if(!append(x,s))return false;
        if(p>=0){
            assert(!(used>>p&1) && (s>>body[p]&1));
            Ray y=x.cross(Q[body[p]]);
            if(!append(y,support(y))){--len;return false;}
            used|=1<<p;
        }
        ++cost;
        return true;
    }
    void drop(int p) {
        --cost;--len;
        if(p>=0){--len;used^=1<<p;}
    }

    // Test a connected component only when every vertex lies in a basis
    // and has degree >=3 in Q plus the component.
    void check(){
        ++tried[cost];
        unsigned h[8]{},required[28]{};
        K old[28]{},avoid[8];
        int nt=0;
        unsigned active=0;
        for(int i=0;i<len;++i){
            for(int j=0;j<i;++j)if(V[i].edge(V[j])){
                h[i]|=1u<<j;h[j]|=1u<<i;
            }
        }
        for(int i=0;i<len;++i)if(popcount(h[i])+popcount(S[i])<3)return;
        for(int i=0;i<len;++i)for(int j=0;j<i;++j)if(h[i]>>j&1){
            auto u=h[i]&h[j];
            U s=S[i]&S[j];
            assert(popcount(u)+popcount(s)<=1);
            if(!s && (!u||u>=(1u<<j)))continue;
            assert(nt<28);
            required[nt]=u|(1u<<i)|(1u<<j);
            active|=required[nt];
            old[nt++]=s?ones[countr_zero(s)]:0;
        }
        if(active+1!=(1u<<len))return;
        ++tested[cost];
        for(int i=0;i<len;++i){
            avoid[i]=all;
            for(U s=S[i];s;s&=s-1)avoid[i]&=~ones[countr_zero(s)];
        }
        K extend=0;
        for(unsigned t=0;t<(1u<<len);++t){
            K ok=all;
            for(unsigned r=t;r;r&=r-1){
                int j=countr_zero(r);
                if(h[j]&t){ok=0;break;}
                ok&=avoid[j];
            }
            if(!ok)continue;
            for(int i=0;i<nt;++i)if(!(required[i]&t))ok&=old[i];
            extend|=ok;
            if(extend==all)break;
        }
        assert(extend);
        masks[cost].insert(extend);
    }

    // Append a unit meeting endpoint i. For a new individual require a
    // mixed edge unless loose is true. For a marked pair at p the contact
    // determines both members, and the mixed flag is read off afterwards.
    template<class Next>
    void adjacent(int i,bool loose,Next next){
        int at=len;
        for(int p=0;p<4;++p)if(!(used>>p&1)){
            if(old_support[body[p]]&S[i])continue; // first ray would be old
            if(S[i]>>body[p]&1)continue; // the other endpoint would be i
            Ray x=V[i].cross(Q[body[p]]);
            U s=support(x);
            if(put(p,x,s)){
                next(at,p,bool(s&S[i]));
                drop(p);
            }
        }
        for(U r=S[i];r;r&=r-1){
            Ray x=V[i].cross(Q[countr_zero(r)]);
            U s=support(x);
            if(put(-1,x,s)){
                next(at,-1,true);
                drop(-1);
            }
        }
        if(!loose)return;
        for(int j=0;j<n;++j)if(!(S[i]>>j&1) && !(old_support[j]&S[i])){
            Ray x=V[i].cross(Q[j]);
            U s=support(x);
            if((s&S[i]) || countr_zero(s)!=j)continue;
            if(put(-1,x,s)){
                next(at,-1,false);
                drop(-1);
            }
        }
    }

    // Some spanning tree covers every individual by a mixed edge.
    void mixed(unsigned pending){
        ++entered[cost];
        if(!pending)check();
        if(cost==budget)return;
        int available=budget-cost;
        for(int i=0;i<len;++i){
            if(popcount(pending&~(1u<<i))>=available)continue;
            adjacent(i,popcount(pending)+2<=available,[&](int at,int p,bool common){
                unsigned rest=pending;
                if(common)rest&=~(1u<<i);
                else if(p<0)rest|=1u<<at;
                if(popcount(rest)<=budget-cost)mixed(rest);
            });
        }
    }

    // A pure triangle has been added. A fourth unit, if an individual,
    // must use a mixed edge. Marked pairs need only touch the component.
    void finish(){
        check();
        if(cost<budget)for(int i=0;i<len;++i)
            adjacent(i,false,[&](int,int,bool){check();});
    }
    void triangle(int i){
        // First vertex i. Reach a supported second member via i. The
        // third member is allowed to have no support at all in Q.
        adjacent(i,true,[&](int j,int,bool){
            if(S[i]&S[j])return; // third is old
            Ray x=V[i].cross(V[j]);
            U s=support(x);
            if(put(-1,x,s)){
                finish();drop(-1);
            }
            for(int p=0;p<4;++p)if(!(used>>p&1) && (s>>body[p]&1)){
                if(put(p,x,s)){
                    finish();drop(p);
                }
            }
        });
    }

    // Seed with a supported individual or a marked pair. Either contains
    // an exterior ray with at least two neighbours in Q.
    void start(int p){
        mixed(p<0?1u:0u);
        for(int i=0;i<len;++i)triangle(i);
        if(budget<4)return;
        // The root unit may be the fourth unit, outside the triangle.
        for(int i=0;i<len;++i)adjacent(i,p>=0,[&](int at,int,bool common){
            if(p<0 && !common)return;
            for(int j=at;j<len;++j)triangle(j);
        });
    }
    void run(){
        std::cin>>n>>m>>d>>budget;
        assert(0<n&&n<64&&0<m&&m<128&&d>0&&3<=budget&&budget<=4);
        for(auto& p:body){std::cin>>p;assert(0<=p&&p<n);}
        for(int i=0;i<n;++i)Q[i]=read_ray();
        for(int i=0;i<n;++i)old_support[i]=support(Q[i]);
        std::vector<Ray> D;
        for(int i=0;i<d;++i)D.push_back(read_ray());
        for(int i=0;i<m;++i){
            U t;std::cin>>t;
            assert(!(t>>n));
            for(;t;t&=t-1)ones[countr_zero(t)]|=K(1)<<i;
        }
        assert(std::cin);
        all=(K(1)<<m)-1;
        for(auto x:D){
            U s=support(x);
            assert(popcount(s)>=2);
            bool ok=put(-1,x,s);
            assert(ok);start(-1);drop(-1);
            for(int p=0;p<4;++p)if(s>>body[p]&1){
                ok=put(p,x,s);
                assert(ok);start(p);drop(p);
            }
        }
        assert(masks[1].empty());
        for(K a:masks[2])for(K b:masks[2])assert(a&b);
        std::cout<<n<<" "<<d<<" "<<budget;
        for(int i=1;i<=budget;++i)
            std::cout<<" | "<<entered[i]<<" "<<tried[i]<<" "<<tested[i]<<" "<<masks[i].size();
        std::cout<<std::endl;
    }
};

int main(){
    for(int i=0;i<5;++i){
        Search s;
        s.run();
    }
}
