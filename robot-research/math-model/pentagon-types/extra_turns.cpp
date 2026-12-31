// Additional local bounds for 055c. Use ../turn-count/sample_tangent.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
using namespace std;

constexpr int N=1024;
constexpr int bit(int i) { return 1<<i; }
using Box=array<int,5>;
struct Task {
    // At a private ray q of m blockers have comparison ratio 1.05.
    int m,q,cap;
};
const Task tasks[]={
    {3,3,472200},
    {4,2,476800},
    {5,1,463400}
};

// Upper H tables, lower mate envelope, and directed correction terms.
// Keep a second copy for periodic indexing.
int H[3][4*N],mate[2*N],fee[2*N],gain[2*N],shared[2*N],turn[2*N];
void read_tables() {
    int n;
    if (!(cin>>n) || n!=N) exit(2);
    for (auto &row:H) {
        for (int i=0;i<2*N;i++) cin>>row[i];
        copy(row,row+2*N,row+2*N);
    }
    for (int &v:mate) cin>>v;
    for (int i=0;i<N;i++) cin>>fee[i]>>gain[i]>>shared[i]>>turn[i];
    if (!cin) exit(2);
    for (int *p:{fee,gain,shared,turn}) copy(p,p+N,p+N);
}

Task t;
int nvar;
long long calls;
unordered_map<long long,int> values;

// Upper sum over the 2N azimuths. Angles are in units of pi/N.
template<int M> int mass(const Box &v) {
    int *h[M];
    for (int i=0;i<M;i++) h[i]=H[i<t.q]+2*N-2*v[i];
    long long sum=0;
    for (int k=0;k<2*N;k++) {
        int b=h[0][k];
        for (int j=1;j<M;j++) b=max(b,h[j][k]);
        sum+=max(0,b-mate[k]);
    }
    return int((sum+(2*N*100-1))/(2*N*100));
}

int value(const Box &v) {
    long long key=0;
    for (int i=0;i<nvar;i++) key=key*(N+1)+v[i];
    auto it=values.find(key);
    if (it!=values.end()) return it->second;

    int val=(t.m==3 ? mass<3>(v) : t.m==4 ? mass<4>(v) : mass<5>(v));
    for (int i=0;i<t.m;i++) {
        int b=v[i];
        val+=(1+(i<t.q))*gain[b]+fee[b];
    }
    values.emplace(key,val);
    return val;
}

int upper(const Box &p,int w) {
    int v=-1000000;
    for (int mask=0;mask<bit(nvar);mask++) {
        Box a=p;
        for (int i=0;i<nvar;i++) if (mask&bit(i)) a[i]+=w;
        v=max(v,value(a));
    }
    return v+int((25000000LL*w*w+3000000LL+N*N-1)/(N*N));
}

// Each turn uses a lower bound throughout the box. Take the best
// matching of the (at most five) eligible neighbours.
int matching(const Box &p,int w) {
    int g[5][5]={},m=t.m;
    int v=0;
    for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) {
        int a=p[i]-p[j]+N;
        int L=a-w,R=a+w;
        assert(0<=L && L<R && R<=2*N);
        int z=(L/N!=(R-1)/N ? 0 : min(turn[L],turn[R==2*N?0:R]));
        g[i][j]=z;
        v=max(v,z);
    }
    if (m>=4) v=max({v,g[0][1]+g[2][3],g[0][2]+g[1][3],g[0][3]+g[1][2]});
    if(m==5)for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=j+1;k<4;k++)if(i!=j&&i!=k)v=max(v,g[i][4]+g[j][k]);
    return v;
}

bool ordered(const Box &p) {
    for (int i=1;i<t.m;i++)
        if (i!=t.q && p[i]<p[i-1]) return false;
    return true;
}
void visit(const Box &p,int w) {
    ++calls;
    if (w<=N/4 && upper(p,w)-matching(p,w)<=t.cap) return;
    if (w==1) {
        cerr<<"Unresolved box at cap "<<t.cap<<" upper "<<upper(p,w)-matching(p,w)<<" angles";
        for (int i=0;i<nvar;i++) cerr<<' '<<p[i];
        cerr<<'\n';
        exit(1);
    }
    w/=2;
    for (int mask=0;mask<bit(nvar);mask++) {
        Box a=p;
        for (int i=0;i<nvar;i++) if (mask&bit(i)) a[i]+=w;
        if (ordered(a)) visit(a,w);
    }
}

// Cyclic dynamic program for four or five ordinary blockers at a centre.
// Both mate frames occur in the winning threshold. The turn reward
// is dropped throughout this test.
void centres(){
    constexpr int M=128, step=N/M;
    static_assert(M*step==N);
    constexpr long long W=2*N*100;
    constexpr long long NEG=-(1ll<<50);
    static long long pref[M][4*N+1],cost[M][M];
    long long mx[6]={};
    for(int a=0;a<=N/4;a+=step){
        for(int i=0;i<M;i++){
            pref[i][0]=0;
            int x=i*step;
            for(int k=0;k<4*N;k++){
                int f=min(mate[k%(2*N)],mate[(k+2*N-2*a)%(2*N)]);
                pref[i][k+1]=pref[i][k]+max(0,H[0][(k+2*N-2*x)%(2*N)]-f);
            }
            int v=(x+N-a)%N;
            long long price=W*(gain[x]+gain[v]+min(fee[x],fee[v]));
            for(int j=0;j<M;j++)cost[i][j]=price;
        }
        // Split each gap at the midway sample between successive blockers.
        for(int i=0;i<M;i++)for(int j=0;j<M;j++){
            int b=j+(j<i?M:0),mid=(i+b)*step;
            cost[i][j]+=pref[i][mid]-pref[i][2*i*step]
                         +pref[j][2*b*step]-pref[j][mid];
        }
        for(int i=0;i<M;i++){
            long long dp[M],nd[M];
            fill(dp,dp+M,NEG);dp[i]=0;
            for(int len=1;len<=5;len++){
                // Close at i. If all blockers coincide, include the full circle.
                for(int j=i;j<M;j++){
                    long long v=dp[j]+cost[j][i]+W*shared[a];
                    if(j==i)v+=pref[i][2*N];
                    mx[len]=max(mx[len],v);
                }
                if(len==5)break;
                fill(nd,nd+M,NEG);
                for(int j=i;j<M;j++)for(int k=j;k<M;k++)
                    nd[k]=max(nd[k],dp[j]+cost[j][k]);
                copy(nd,nd+M,dp);
            }
        }
    }
    for(int i=4;i<=5;i++){
        long long val=(mx[i]+W-1)/W;
        int err=i*((150000+M-1)/M)+(35000000+M*M-1)/(M*M);
        cout<<i<<" generic "<<val<<" plus "<<err<<" gives "<<val+err<<"\n";
        if(val+err>(i==4?681500:708000))exit(1);
    }
}

int main() {
    read_tables();
    for (Task task:tasks) {
        t=task;
        nvar=t.m;
        calls=0;
        values.clear();
        visit({},N);
        cout<<t.m<<' '<<t.q<<" private "<<t.cap<<" boxes "<<calls
            <<" samples "<<values.size()<<'\n';
    }
    centres();
}
