// 049zzk. Four Yu-Oh body alignments and coverage of all 18 further rays.
#include "../squared_intervals.hpp"
#include <iostream>
#include <bit>
#include <vector>
#include <algorithm>
#include <ctime>
#include <string>
namespace alignment {
using namespace cosine;
using U=std::uint64_t;
struct TestAnchor {
    using Triple=std::array<int,3>;
    std::vector<Triple>sums,products;
    std::vector<std::array<int,2>> pairs,ends;
    int n,m;
    long long boxes=0;
    int budget=0;
    Interval c[64][64];

    // Positions 0..3 are body diagonals, 4..12 are the other
    // Yu-Oh rays. The three terminals at body i are 13+3*i+j.
    std::array<int,3> Y[25]{};
    int u[25][25]{};
    int f[18],w[18],remaining;
    Mask touch[64]{},occupy[64]{};
    bool block[25][25]{};
    std::vector<int> incident[18];
    Mask free;
    static int dot(std::array<int,3> a,std::array<int,3> b){
        return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
    }
    TestAnchor(){
        for(int i=0;i<4;i++){
            Y[i]={1,(i&1)?1:-1,(i&2)?1:-1};
            for(int j=0;j<3;j++){
                auto t=Y[i];t[j]*=-2;Y[13+3*i+j]=t;
            }
        }
        for(int i=0;i<3;i++){
            Y[4+i][i]=1;
            for(int j=0;j<2;j++){
                auto& s=Y[7+2*i+j];
                s[(i+1)%3]=1;s[(i+2)%3]=j?1:-1;
            }
        }
        for(int i=0;i<25;i++)for(int j=0;j<25;j++){
            int t=dot(Y[i],Y[j]);
            int b=dot(Y[i],Y[i])*dot(Y[j],Y[j]);
            assert(!(36*t*t%b));
            u[i][j]=36*t*t/b;
        }
        for(int i=0;i<25;i++)for(int j=0;j<i;j++){
            for(int h=0;h<13;h++)
                if(!u[i][h]&&!u[j][h])block[i][j]=block[j][i]=true;
        }
    }
    bool fits(int i,int j,int a)const{
        auto t=c[i][j];return 36*t.lo<=a*One&&a*One<=36*t.hi;
    }
    // Each crossing basis uses either one singleton or a pair
    // of the 18. These sets of labels must be disjoint.
    bool compatible(int i,int y,int k)const{
        for(int j=0;j<k;j++){
            if(!fits(i,f[j],u[y][w[j]]))return false;
            if(y>=13&&y==w[j])return false;
            if(block[y][w[j]] && (touch[i]&touch[f[j]]))return false;
        }
        return true;
    }
    bool check(int k,Mask taken=0){
        // A stopped compatibility test keeps the box.
        if(!remaining)return true;
        --remaining;
        if(k<4){
            if(taken&occupy[f[k]])return false;
            int l=f[k]<n?13+3*k:k;
            for(int t=l;t<l+(f[k]<n?3:1);t++)if(compatible(f[k],t,k)){
                w[k]=t;if(check(k+1,taken|occupy[f[k]]))return true;
            }
            return false;
        }
        auto todo=free&~taken;
        if(!todo)return true;
        int a=std::countr_zero(todo);
        assert(k<n);
        f[k]=a;
        for(int y=13;y<25;y++)if(compatible(a,y,k)){
            w[k]=y;if(check(k+1,taken|bit(a)))return true;
        }
        for(int j:incident[a])if(!(occupy[j]&taken)){
            f[k]=j;
            for(int y=0;y<13;y++)if(compatible(j,y,k)){
                w[k]=y;if(check(k+1,taken|occupy[j]))return true;
            }
        }
        return false;
    }

    bool contract(Box& b){
        Wide prev=-1;
        for(int pass=0;pass<32;pass++){
            for(auto [i,j,k]:sums){
                Interval& x=b[i];Interval& y=b[j];Interval& z=b[k];
                if(!x.meet(One-y.hi-z.hi,One-y.lo-z.lo)||
                   !y.meet(One-x.hi-z.hi,One-x.lo-z.lo)||
                   !z.meet(One-x.hi-y.hi,One-x.lo-y.lo))return false;
            }
            for(auto [i,j]:pairs){
                if(!b[i].meet(0,One-b[j].lo)||!b[j].meet(0,One-b[i].lo))return false;
            }
            for(auto [i,j,k]:products)
                if(!product(b[i],b[j],b[k]))return false;
            Wide w=0;
            for(int i=0;i<m;i++)w+=b[i].hi-b[i].lo;
            if(prev>=0&&prev-w<=16)break;
            prev=w;
        }
        return true;
    }

    bool possible(const Box& b){
        for(int i=0;i<n;++i){
            c[i][i]={One,One};
            for(int j=0;j<i;++j)c[i][j]=c[j][i]=b[number(i,j)];
        }
        int r=n;
        for(auto [a,d]:ends){
            c[r][r]={One,One};
            for(int i=0;i<r;++i){
                auto x=c[a][i],y=c[d][i];
                Interval t{One-x.hi-y.hi,One-x.lo-y.lo};
                if(!t.meet(0,One))return false;
                c[i][r]=c[r][i]=t;
            }
            ++r;
        }
        remaining=5000;
        U g[64]{};
        for(int i=0;i<r;i++)for(int j=0;j<i;j++){
            auto t=c[i][j];
            auto fits=[&](int a){return 36*t.lo<=a*One&&a*One<=36*t.hi;};
            bool yes=i<n?(fits(1)||fits(4)||fits(16)||fits(25)):j<n?(fits(8)||fits(32)):fits(4);
            if(yes)g[i]|=U(1)<<j;
        }
        for(int i=0;i<r;i++)for(U s=g[i];s;s&=s-1){
            int j=std::countr_zero(s);
            auto t=g[i]&g[j];
            if(!t)continue;
            f[0]=i;f[1]=j;
            for(U q=t;q;q&=q-1){
                int k=std::countr_zero(q);f[2]=k;
                for(U h=t&g[k];h;h&=h-1){
                    f[3]=std::countr_zero(h);
                    if(check(0))return true;
                }
            }
        }
        return false;
    }

    Wide width(const Box& b){
        Wide z=0;
        for(int i=0;i<m;++i)z+=b[i].hi-b[i].lo;
        return z;
    }
    bool exclude(Box& b,int depth){
        ++boxes;
        if(!contract(b)||!possible(b))return true;
        if(!depth||--budget<0)return false;
        int split=-1,cut=0;
        Wide start=width(b),score=3*start;
        for(int i=m-1;i>=0;i--){
            int mid=(b[i].lo+b[i].hi)/2;
            if(mid<=b[i].lo||mid>=b[i].hi)continue;
            Box left=b,right=b;
            left[i].hi=right[i].lo=mid;
            bool l=contract(left),r=contract(right);
            if(!l&&!r)return true;
            if(!l)b=right;
            else if(!r)b=left;
            else{
                Wide wl=width(left),wr=width(right);
                Wide cost=wl+wr+std::max(wl,wr);
                if(cost<score){score=cost;split=i;cut=mid;}
                for(int j=0;j<m;++j){
                    b[j].lo=std::min(left[j].lo,right[j].lo);
                    b[j].hi=std::max(left[j].hi,right[j].hi);
                }
            }
        }
        if(!possible(b))return true;
        if(split<0||b[split].lo>=cut||b[split].hi<=cut||4*width(b)<3*start){
            if(start==width(b))return false;
            return exclude(b,depth-1);
        }
        Box other=b;
        b[split].hi=other[split].lo=cut;
        return exclude(b,depth-1)&&exclude(other,depth-1);
    }

    bool refuted(int size,const Mask*g,int depth=120,int limit=1000){
        assert(size==18);
        n=size;free=bit(n)-1;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if((g[i]&bit(j))&&(g[i]&g[j]))free&=~bit(i);
        m=n*(n-1)/2;budget=limit;
        sums.clear();pairs.clear();products.clear();ends.clear();
        Box b{};
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            b[number(i,j)]={0,(g[i]&bit(j))?0:One};
            if(!(g[i]&bit(j)))continue;
            auto common=g[i]&g[j];
            if(!common){
                ends.push_back({i,j});
                for(int k=0;k<n;k++)if(k!=i&&k!=j)pairs.push_back({number(k,i),number(k,j)});
            }else if(common<bit(j)){
                int k=std::countr_zero(common);
                for(int u=0;u<n;u++)if(u!=i&&u!=j&&u!=k)sums.push_back({number(u,i),number(u,j),number(u,k)});
            }
            for(auto s=g[i]&~g[j]&~bit(j);s;s&=s-1)for(auto t=g[j]&~g[i]&~bit(i);t;t&=t-1){
                int a=std::countr_zero(s),d=std::countr_zero(t);
                products.push_back({number(a,j),number(i,d),number(a,d)});
            }
        }
        assert(n+ends.size()<=64);
        for(int i=0;i<n;++i){
            touch[i]=g[i];occupy[i]=bit(i);incident[i].clear();
        }
        int j=n;
        for(auto [a,d]:ends){
            touch[j]=occupy[j]=bit(a)|bit(d);
            incident[a].push_back(j);incident[d].push_back(j);
            ++j;
        }
        return exclude(b,depth);
    }
};
}
int main(int argc,char**argv){
    int n;
    long long seen=0,left=0;
    alignment::TestAnchor t;
    while(std::cin>>n){
        assert(n==18);
        cosine::Mask G[18];for(int i=0;i<n;i++)std::cin>>G[i];
        ++seen;
        if(!t.refuted(n,G,argc>1?std::stoi(argv[1]):120,argc>2?std::stoi(argv[2]):1000)){
            ++left;
            std::cout<<n;
            for(int i=0;i<n;i++)std::cout<<" "<<G[i];
            std::cout<<"\n";
        }
    }
    std::cerr<<seen<<" boxes "<<t.boxes<<" left "<<left<<" cpu "<<float(clock())/CLOCKS_PER_SEC<<"\n";
}
