// Connected canonicalisation below uses the colour refinement of generate.cpp.
// Only the in-memory key for the isomorphism test uses connected components.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <unordered_set>
#include <string>
#include <vector>
using namespace std;
#ifndef KS_INTERIORS
#define KS_INTERIORS 15
#endif
constexpr int L=KS_INTERIORS;
using Mask=unsigned;
using Graph=array<Mask,L>;
using Cells=array<Mask,L>;
Mask bit(int i){return 1u<<i;}
int low(Mask x){return countr_zero(x);}
using Key=__uint128_t;
struct Hash{
    size_t operator()(Key x)const{return size_t(x)+size_t(x>>64)*137128741;}
};
Key canonical(const Graph& g,Cells cells,int d,int n){
    for(int j=0;j<d;){
        Mask a=cells[j];
        int i=0;
        for(;i<d;i++){
            int t=popcount(g[low(cells[i])]&a);
            Mask s=cells[i]&(cells[i]-1);
            while(s&&popcount(g[low(s)]&a)==t)s&=s-1;
            if(!s)continue;
            Mask by[L+1]{};
            for(s=cells[i];s;s&=s-1)by[popcount(g[low(s)]&a)]|=s&-s;
            int k=0;
            for(Mask h:by)if(h)k++;
            for(int y=d-1;y>i;y--)cells[y+k-1]=cells[y];
            int b=i;
            for(Mask h:by)if(h)cells[b++]=h;
            d+=k-1;
            break;
        }
        if(i==d)j++;else j=0;
        if(d==n)break;
    }
    if(d==n){
        Key x=0;
        for(int i=1;i<n;i++){
            Mask w=g[low(cells[i])];
            for(int j=0;j<i;j++)x=2*x+bool(w&cells[j]);
        }
        return x;
    }
    int j=0;while(has_single_bit(cells[j]))++j;
    Mask tried=0;
    for(int i=d;i>j;i--)cells[i]=cells[i-1];
    Key best=~Key(0);
    for(Mask s=cells[j];s;s&=s-1){
        Mask y=s&-s;
        bool skip=false;
        for(Mask z=tried;z;z&=z-1)
            if(!((g[low(y)]^g[low(z)])&~(y|(z&-z))))skip=true;
        if(skip)continue;
        tried|=y;
        Mask orig=cells[j];cells[j]=y;cells[j+1]=orig^y;
        best=min(best,canonical(g,cells,d+1,n));
        cells[j]=orig;
    }
    return best;
}
Key key(const Graph& g,int n){
    array<pair<int,Key>,L> parts;
    int k=0;
    Mask left=bit(n)-1;
    while(left){
        Mask a=left&-left;
        Mask free=a;
        while(free){
            int x=low(free);free&=free-1;
            free|=g[x]&~a;
            a|=g[x];
        }
        left^=a;
        int m=popcount(a);
        parts[k++]={m,m==1?0:m==2?1:canonical(g,{a},1,m)};
    }
    sort(parts.begin(),parts.begin()+k);
    // Each positive component size m is written as m-1 zeros then a 1.
    Key value=1;
    for(int i=0;i<k;i++){
        auto [m,x]=parts[i];
        value=((value<<m)|1)<<(m*(m-1)/2)|x;
    }
    return value;
}
vector<Graph> trees(){
    vector<Graph> layer(1);
    for(int i=0;i<L;i++){
        unordered_set<Key,Hash> seen;
        vector<Graph> next;
        for(Graph g:layer){
            for(int y=0;y<=i;y++){
                Graph h=g;
                if(y<i){
                    if(popcount(g[y])>=3)continue;
                    h[i]|=bit(y);h[y]|=bit(i);
                }
                if(seen.insert(key(h,i+1)).second)next.push_back(h);
            }
        }
        layer.swap(next);
        cerr<<i+1<<" forests "<<layer.size()<<endl;
    }
    return layer;
}
long long visits=0,all=0,covered=0;
long long counter[L+1][L+1]{};

void emit(const Graph& g){
    int acc=0,u=0;
    cout<<char(L+63);
    for(int i=0;i<L;i++)for(int j=0;j<i;j++){
        acc=2*acc+bool(g[i]&bit(j));
        if(++u==6){
            cout<<char(acc+63);u=acc=0;
        }
    }
    if(u)cout<<char(63+(acc<<(6-u)));
    cout<<'\n';
}
unordered_set<Key,Hash> seen;
void add(Graph g,int f,int t){
    visits++;
    if(!seen.insert(key(g,L)).second)return;
    ++all;
    Mask skip=0;
    for(int i=0;i<L;i++)if(!g[i])skip|=bit(i);
    if(!skip){covered++;counter[f][t]++;emit(g);}
    // Only the first z isolated vertices need be used for a choice with z of them.
    Mask reach[L]{};
    for(int i=0;i<L;i++){
        Mask v=g[i]|bit(i);
        for(int r=0;r<2;r++)for(Mask s=v;s;s&=s-1)v|=g[low(s)];
        reach[i]=(bit(L)-1)&~v;
    }
    Mask free=bit(L)-1;
    while(free){
        int i=low(free);free&=free-1;
        Mask b=free&reach[i];
        while(b){
            int j=low(b);b&=b-1;
            for(Mask c=b&reach[j];c;c&=c-1){
                int k=low(c);
                Graph h=g;
                h[i]|=bit(j)|bit(k);
                h[j]|=bit(i)|bit(k);
                h[k]|=bit(i)|bit(j);
                add(h,f,t+1);
                if(!g[k])c&=~(skip^bit(k));
            }
            if(!g[j])b&=~skip;
        }
        if(!g[i])free&=~skip;
    }
}
int main(int argc,char** argv){
    static_assert(L<=15);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==2);
    int sides=stoi(argv[1]);
    assert(0<=sides && sides<L);
    auto layer=trees();
    for(int j=0;j<(int)layer.size();j++){
        int f=0;for(auto a:layer[j])f+=popcount(a);
        assert(f%2==0);
        if(f/2!=sides)continue;
        add(layer[j],f/2,0);
        seen.clear();

    }
    cerr<<"sides "<<sides<<" by triple count";
    for(int j=0;j<=L;j++)cerr<<" "<<counter[sides][j];
    cerr<<endl;
    cout.flush();assert(cout.good());
    cerr<<"visits "<<visits<<" all "<<all<<" covered "<<covered<<endl;
}
