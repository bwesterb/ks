// Rooted generation of square-free critical graphs with maximum degree d.
// Read graph6 lists of square-free graphs on n-d-1 with minimum degree 2.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <ctime>

using M=cosine::Mask;
using cosine::bit;
using U=std::uint64_t;
using std::popcount;
using std::countr_zero;
int n;
M full;
long long inputs,accepted,forests,joined,probe,tested,crit,e12,e40;
#define FOREACH(i,b) for(M _##i=b,i=0;_##i && ((i=countr_zero(_##i)),true);_##i&=_##i-1)

bool proper(const M* g,M rest,M a=0,M b=0,M c=0){
    if(!rest)return true;
    int i=countr_zero(rest);
    M h=g[i],t=bit(i);
    rest^=t;
    if(!(h&a)&&proper(g,rest,a|t,b,c))return true;
    if(!a)return false;
    if(!(h&b)&&proper(g,rest,a,b|t,c))return true;
    if(!b)return false;
    return !(h&c)&&proper(g,rest,a,b,c|t);
}

struct Group {
    M v,nb;
    U miss1,miss2;
};
struct Search {
    int r,d,t;
    M h[18],g[18],candidate,need;
    int degree[18],tri[18];
    U miss1[18],miss2[18];
    std::vector<Group> groups[2][18];
    Group pick[10];
    int mate[10];

    // Sample complete proper colourings of R. A positive mask is
    // conclusive. A miss leads to exact search.
    std::vector<std::array<M,3>> colours;
    void sample(M rest,M a,M b,M c){
        if(!rest){colours.push_back({a,b,c});return;}
        int i=countr_zero(rest);
        M x=h[i],m=bit(i);
        rest^=m;
        if(!(x&a))sample(rest,a|m,b,c);
        if(a&&!(x&b))sample(rest,a,b|m,c);
        if(b&&!(x&c))sample(rest,a,b,c|m);
    }
    void masks() {
        std::fill(miss1,miss1+r,0);
        std::fill(miss2,miss2+r,0);
        for(int i=0;i<64;i++){
            const auto& A=colours[(i/3)*colours.size()/22];
            FOREACH(j,((bit(r)-1)^A[i%3]))miss1[j]|=U(1)<<i;
            FOREACH(j,((bit(r)-1)^A[(i+1)%3]))miss2[j]|=U(1)<<i;
        }
    }

    void try_full(){
        ++probe;
        std::copy(h,h+r,g);
        g[n-1]=full^(bit(r)-1)^bit(n-1);
        for(int i=0;i<d;i++){
            g[r+i]=bit(n-1)|pick[i].v;
            if(mate[i]>=0)g[r+i]|=bit(r+mate[i]);
            FOREACH(j,pick[i].v)g[j]|=bit(r+i);
        }
        // Root first and degree-rich vertices early in the scan.
        M adj[18]{};
        int order[18];
        int q=0;
        order[n-1]=q++;
        for(int i=0;i<d;i++){
            order[r+i]=q++;
            FOREACH(j,pick[i].v)order[j]=q++;
        }
        for(int i=0;i<r;i++)if(!(g[i]&g[n-1]))order[i]=q++;
        assert(q==n);
        for(int i=0;i<n;++i)FOREACH(j,g[i])adj[order[i]]|=bit(order[j]);
        if(proper(adj,full))return;
        ++tested;
        for(int j=0;j<n;++j)if(!proper(adj,full^bit(j)))return;
        ++crit;
        cosine::Test w;
        if(w.refuted(n,adj,12))return;
        ++e12;
        if(w.refuted(n,adj,40))return;
        ++e40;
        std::cout<<n;
        for(int j=0;j<n;j++)std::cout<<" "<<adj[j];
        std::cout<<"\n";
    }

    void join(M paired,U viable){
        if(!paired){
            ++joined;
            if(!viable)try_full();
            return;
        }
        int i=countr_zero(paired);
        paired^=bit(i);
        FOREACH(j,paired)if(!(pick[i].nb&pick[j].v)){
            mate[i]=j;mate[j]=i;
            auto good=(pick[i].miss1&pick[j].miss2)|(pick[i].miss2&pick[j].miss1);
            join(paired^bit(j),viable&good);
            mate[i]=mate[j]=-1;
        }
    }

    void find(M rest,M required,int i,int count,M paired,U viable){
        if(i==d){
            if(required)return;
            ++forests;
            join(paired,viable);
            return;
        }
        int min=2*(d-i)-count;
        if(popcount(required)>(d-1)*(d-i)-count)return;
        do{
            if(popcount(rest)<min)return;
            int k=countr_zero(required?required:rest);
            for(int j=(d-i==count);j<=int(count>0);++j){
                for(auto& a:groups[j][k]){
                    if((a.v&rest)!=a.v)continue;
                    pick[i]=a;
                    find(rest^a.v,required&~a.v,i+1,count-j,
                         paired|(j<<i),j?viable:(viable&(a.miss1|a.miss2)));
                }
            }
            if(required)return;
            rest^=bit(k);
        }while(rest);
    }

    void append(M v,M nb,M todo,int edges,U f,U l){
        int k=popcount(v);
        if(k){
            bool ok=true;
            FOREACH(i,v)if(degree[i]+1==d && tri[i]+bool(h[i]&v)>t)ok=false;
            if(ok){
                for(int s=0;s<=1;s++){
                    int deg=k+1+s;
                    if((t>0||s==0)&&deg<=d&&deg>=3&&(deg<d||edges+s<=t)){
                        FOREACH(i,v)groups[s][i].push_back({v,nb,f,l});
                    }
                }
            }
            if(k==d-1)return;
        }
        while(todo){
            int i=countr_zero(todo);todo^=bit(i);
            if(!(h[i]&nb))append(v|bit(i),nb|h[i],todo,edges+bool(h[i]&v),f&miss1[i],l&miss2[i]);
        }
    }
    void input(const std::string& code){
        ++inputs;
        r=(int)code[0]-63;
        d=n-r-1;
        if(d>8||d<4)return;
        assert(r>=8&&r<=13);
        std::fill(h,h+r,0);
        int p=0;
        for(int j=1;j<r;j++)for(int i=0;i<j;i++,p++){
            if(((int)code[1+p/6]-63)>>(5-p%6)&1){
                h[i]|=bit(j);h[j]|=bit(i);
            }
        }
        need=candidate=0;
        int mint=0;
        for(int i=0;i<r;i++){
            int k=degree[i]=popcount(h[i]);
            if(k>d)return;
            assert(k>=2);
            int b=0;
            FOREACH(j,h[i])b+=bool(h[i]&h[j]);
            tri[i]=b/2;
            if(k==2)need|=bit(i);
            if(k<d)candidate|=bit(i);
            else mint=std::max(mint,b/2);
        }
        if(popcount(candidate)<2*d-2*(d/2)||popcount(need)>(d-1)*d-2*mint)return;
        ++accepted;
        colours.clear();
        sample(bit(r)-1,0,0,0);
        if(colours.empty())return;
        masks();
        std::fill(mate,mate+d,-1);
        for(t=mint;2*t<=d;t++){
            if(popcount(candidate)<2*d-2*t||popcount(need)>d*(d-1)-2*t)continue;
            for(int i=0;i<r;i++)for(int j=0;j<2;j++)groups[j][i].clear();
            append(0,0,candidate,0,~U(0),~U(0));
            find(candidate,need,0,2*t,0,~U(0));
        }
    }
};
void status(){
 std::cerr<<n<<" in "<<inputs<<" pass "<<accepted<<" forests "<<forests<<" graphs "<<joined<<" probe "<<probe<<" fail "<<tested<<" crit "<<crit<<" partial "<<e12<<" out "<<e40<<" cpu "<<float(clock())/CLOCKS_PER_SEC<<std::endl;
}
int main(int argc,char**argv){
    assert(argc>=2);
    n=std::stoi(argv[1]);
    assert(17<=n&&n<=18);full=bit(n)-1;
    Search s;
    std::string code;
    while(std::cin>>code){
        s.input(code);
        if(inputs%5000==0)status();
    }
    status();
}
