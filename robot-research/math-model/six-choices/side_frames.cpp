#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
using namespace std;

using Bits = unsigned;
int wt(Bits b){return popcount(b);}
int first(Bits b){return countr_zero(b);}
constexpr int U[]={0,0,0,1,1,2};
constexpr int V[]={1,2,3,2,3,3};
int label(int c){return U[c]^V[c];}
int signid(int c){return U[c] ? -label(c) : label(c);}

int T,blockcount,excess;
int octet[40],pairid[12];
int r[6],old[6],ax[4],side[4],mincount[7];
long long visited,outputs;
bool stream;
struct Matching{
    int size=0;
    int a[4]{},b[4]{};
    void append(int x,int y){a[size]=x;b[size++]=y;}
};
vector<Matching> opts[6];
Matching at[6];

void matchings(int e, Bits west, Bits east, Matching m) {
    if(!west){
        for(;east;east&=east-1)m.append(-1,first(east));
        opts[e].push_back(m);
        return;
    }
    int x=first(west);
    west &= west-1;
    auto u=m;
    u.append(x,-1);
    matchings(e,west,east,u);
    for(Bits z=east;z;z&=z-1){
        auto v=m;
        v.append(x,first(z));
        matchings(e,west,east^(1u<<first(z)),v);
    }
}

void emit(int q){
    ++visited;
    int n=2*(T-1-q)-excess;
    int N=n+9+q;
    if(N<26||N>30||n<15)return;
    for(int i=1;i<=3;i++)
        if(ax[i]+1>T-10 || T-1-q-side[i]<6)return;

    int ax0=N-3, k=blockcount, kold=n+6, count=0;
    using Triple=array<int,3>;
    Triple B[20];
    int sig[30]{};
    unsigned adj[30]{},extra[30]{};
    auto pair=[&](int i,int j){extra[i]|=1u<<j;extra[j]|=1u<<i;};
    B[count++]={ax0,ax0+1,ax0+2};
    for(int e=0;e<6;e++){
        int i=n+e, a=ax0+label(e)-1;
        sig[i]=signid(e);
        if(old[e]){
            sig[kold]=-sig[i];
            B[count++]={a,i,kold++};
        }else pair(a,i);
        for(int j=0;j<r[e]-old[e];j++){
            const auto& m=at[e];
            int x=j<m.size?m.a[j]:-1, y=j<m.size?m.b[j]:-1;
            if(x<0)octet[x=k++]=U[e];
            if(y<0)octet[y=k++]=V[e];
            B[count++]={i,x,y};
        }
    }
    assert(count==T && k==n && kold==ax0);
    int d[30]{},deg[30]{};
    for(int j=0;j<T;j++)for(int h=0;h<3;h++){
        int x=B[j][h],y=B[j][(h+1)%3];
        d[x]++;
        assert(!((adj[x]|extra[x])>>y&1));
        adj[x]|=1u<<y;adj[y]|=1u<<x;
    }
    int tri=0;
    for(int i=0;i<N;i++){
        assert(d[i]&&d[i]<=T-10);
        int k=0,z=0;
        for(Bits f=adj[i];f;f&=f-1){
            k+=d[first(f)]-1;
            z+=d[first(f)]>1;
        }
        for(Bits f=extra[i];f;f&=f-1)k+=d[first(f)];
        int need=d[i]==1||z<=1;
        if(!z && d[i]==T-10)need=2;
        if(i>=ax0&&wt(extra[i])<need)return;
        k+=max(0,need-wt(extra[i]));
        if(d[i]+k>T-6)return;
        deg[i]=2*d[i]+max(need,wt(extra[i]));
        unsigned h=adj[i]|extra[i];
        for(int j=0;j<i;j++){
            unsigned common=h&(adj[j]|extra[j]);
            if(common&(common-1))return;
            tri+=common && (h>>j&1);
            if((h>>j&1) && d[i]+d[j]>T-8)return;
        }
    }
    if(tri!=3*T)return;
    for(int j=0;j<T;j++){
        auto [x,y,z]=B[j];
        if(deg[x]+deg[y]+deg[z]>N-12)return;
        if(d[x]+d[y]+d[z]>T-6-int(T>=15))return;
    }

    ++outputs;
    if(!stream)return;
    cout<<N<<" 8 "<<n<<" "<<ax0<<" ";
    for(int i=0;i<n;i++)cout<<octet[i];
    for(int i=n;i<ax0;i++)cout<<" "<<sig[i];
    cout<<" 1 2 3";
    for(int j=0;j<T;j++)for(int y:B[j])cout<<" "<<y;
    cout<<'\n';
}

void rec(int e,int cnt,int q){
    if(e==6){if(cnt==T-1)emit(q);return;}
    if(cnt+mincount[e]>T-1)return;
    for(const auto& m:opts[e]){
        at[e]=m;
        int a=label(e);
        for(int h=0;h<=1;h++){
            old[e]=h;
            ax[a]+=h;
            for(int t=max(m.size,1)+h;t<=min({T-10,6,T-1-cnt-mincount[e+1]});t++){
                r[e]=t;
                side[a]+=t-h;
                rec(e+1,cnt+t,q+h);
                side[a]-=t-h;
            }
            ax[a]-=h;
        }
    }
}

int main(int argc,char** argv){
    assert(argc==2||argc==3);
    T=stoi(argv[1]);assert(12<=T&&T<=20);
    stream=(argc==3);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int words=0;
    while(cin>>blockcount){
        words++;excess=0;
        bool triple=false;
        for(int i=0;i<blockcount;i++){
            cin>>octet[i]>>pairid[i];
            excess+=wt(pairid[i])-1;
            triple|=wt(pairid[i])==3;
        }
        assert(cin);
        if(triple&&T==12)continue;
        if(2*T+7-excess-6>30 || 2*T+7-excess<26)continue;
        for(int e=5;e>=0;e--){
            Bits west=0,east=0;
            for(int i=0;i<blockcount;i++)if(pairid[i]>>e&1){
                assert(octet[i]==U[e]||octet[i]==V[e]);
                (octet[i]==U[e]?west:east)|=1u<<i;
            }
            opts[e].clear();
            matchings(e,west,east,Matching{});
            mincount[e]=mincount[e+1]+max({wt(west),wt(east),1});
        }
        rec(0,0,0);
    }
    assert(cin.eof()&&cout.good()&&words==351);
    cerr<<"T "<<T<<" visits "<<visited<<" outputs "<<outputs<<endl;
}
