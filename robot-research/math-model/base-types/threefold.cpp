// Local bounds at a ray in three bases with all mates private.
// Read the directed tables of ../turn-count/sample_tangent.py.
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
    // m private blockers. Transfer costs included.
    int m,cap;
};
const Task tasks[]={
    {2,530000},
    {3,715000}
};

int H[3][4*N],mate[4*N],fee[N],gain[N],shared[N],turn[N];
void read_tables() {
    int n;
    if (!(cin>>n) || n!=N) exit(2);
    for (auto &row:H) {
        for (int i=0;i<2*N;i++) cin>>row[i];
        copy(row,row+2*N,row+2*N);
    }
    for (int i=0;i<2*N;i++) cin>>mate[i];
    copy(mate,mate+2*N,mate+2*N);
    for (int i=0;i<N;i++) cin>>fee[i]>>gain[i]>>shared[i]>>turn[i];
    if (!cin) exit(2);
}

Task t;
int nvar;
long long calls;
unordered_map<long long,int> values;

// Mate frame phases 0, v[0], v[1]. Blocker azimuths v[2], ...
template<int M> int mass(const Box &v) {
    const int *h[M];
    for (int i=0;i<M;i++) h[i]=H[2]+2*N-2*v[i+2];
    const int *ma=mate+2*N-2*v[0], *mb=mate+2*N-2*v[1];
    long long total=0;
    for (int k=0;k<2*N;k++) {
        int b=h[0][k];
        for (int j=1;j<M;j++) b=max(b,h[j][k]);
        int w=min({mate[k],ma[k],mb[k]});
        total+=max(0,b-w);
    }
    return int((total+(2*N*100-1))/(2*N*100));
}

int value(const Box &v) {
    long long key=0;
    for (int i=0;i<nvar;i++) key=key*(N+1)+v[i];
    auto it=values.find(key);
    if (it!=values.end()) return it->second;

    int val=(t.m==2 ? mass<2>(v) : mass<3>(v));
    int a=v[0], b=v[1];
    val+=shared[a%N]+shared[b%N]+shared[(N+a-b)%N];
    val+=43400*t.m;
    for (int i=0;i<t.m;i++) {
        int x=v[i+2]%N,y=(x+N-a)%N,z=(x+N-b)%N;
        val+=gain[x]+gain[y]+gain[z]
            +min({fee[x],fee[y],fee[z]});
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
    // With m<=3 the matching is a single best turn.
    int best=0;
    for (int i=2;i<nvar;i++) for (int j=2;j<i;j++) {
        int a=p[i]-p[j]+N, L=a-w,R=a+w;
        assert(0<=L && L<R && R<=2*N);
        if (L/N==(R-1)/N) best=max(best,min(turn[L%N],turn[R%N]));
    }
    return v-best+int((33000000LL*w*w+3000000LL+N*N-1)/(N*N))
          +(181000*t.m*w+N-1)/N;
}

bool ordered(const Box &p,int w) {
    // Sort phase gaps at fixed period pi/2. Keep the first blocker
    // in the first half, and sort blockers of equal multiplicity.
    if (p[1]>=N/2 || 2*p[0]>p[1]+w || 2*p[1]>p[0]+w+N/2) return false;
    if (p[2]>=N/2) return false;
    for (int i=1;i<t.m;i++)
        if (p[i+2]<p[i+1]) return false;
    return true;
}
void visit(const Box &p,int w) {
    ++calls;
    if (w<=N/4 && upper(p,w)<=t.cap) return;
    if (w==1) {
        cerr<<"Unresolved box at cap "<<t.cap<<" upper "<<upper(p,w)<<" angles";
        for (int i=0;i<nvar;i++) cerr<<' '<<p[i];
        cerr<<'\n';
        exit(1);
    }
    w/=2;
    for (int mask=0;mask<bit(nvar);mask++) {
        Box a=p;
        for (int i=0;i<nvar;i++) if (mask&bit(i)) a[i]+=w;
        if (ordered(a,w)) visit(a,w);
    }
}
int main() {
    read_tables();
    for (Task task:tasks) {
        t=task;
        nvar=t.m+2;
        calls=0;
        values.clear();
        visit({},N);
        cout<<t.m<<" cap "<<t.cap<<" boxes "<<calls<<" samples "<<values.size()<<endl;
    }
}
