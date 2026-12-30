// Local upper bounds for 043c, using sample_four.py as standard input.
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
// Adapted from ../turn-count/check_tangent.cpp for note 043c.
// L = loose private, W = private wing, C = centre.
enum Kind {L,W,C};
struct Task {
    Kind kind;
    int m,q,cap;
};
const Task tasks[] = {
    {L,1,0,159700}, {L,1,1,253200},
    {L,2,0,295750}, {L,2,1,389250}, {L,2,2,482750},
    {L,3,0,336800}, {L,3,1,430300}, {L,3,2,523800},
    {L,4,0,365000}, {L,4,1,471350},
    {W,1,0,133300}, {W,1,1,223150},
    {W,2,0,256800}, {W,2,1,346650}, {W,2,2,436500},
    {W,3,0,285300}, {W,3,1,375150}, {W,4,0,313800},
    {C,1,0,200000}, {C,1,1,320000},
    {C,2,0,360000}, {C,2,1,473900}, {C,2,2,610000},
    {C,3,0,418200}, {C,3,1,541750}, {C,4,0,469500}
};

// Upper H tables, lower mate envelope, and directed correction terms.
// Keep a second copy for periodic indexing.
int H[3][4*N],mate[3][2*N],fee[2*N],gain[2*N],shared[2*N],turn[2*N];
void read_tables() {
    int n;
    if (!(cin>>n) || n!=N) exit(2);
    for (auto &row:H) {
        for (int i=0;i<2*N;i++) cin>>row[i];
        copy(row,row+2*N,row+2*N);
    }
    for (auto &row:mate) for (int &v:row) cin>>v;
    for (int i=0;i<N;i++) cin>>fee[i]>>gain[i]>>shared[i]>>turn[i];
    if (!cin) exit(2);
    for (int *p:{fee,gain,shared,turn}) copy(p,p+N,p+N);
}

Task t;
int ratio[4],nvar,offset;
long long calls;
unordered_map<long long,int> values;

// Upper sum over the 2N azimuth samples. Coord 0 at a centre is
// the second mate angle.
template<int M> int mass(const Box &v) {
    int a=(t.kind==C)?v[0]:0;
    int *h[M];
    for (int i=0;i<M;i++) h[i]=H[ratio[i]]+2*N-2*v[i+offset];
    long long sum=0;
    for (int k=0;k<2*N;k++) {
        int b=h[0][k];
        for (int j=1;j<M;j++) b=max(b,h[j][k]);
        int w=mate[t.kind][k];
        if (a) w=min(w,mate[C][(k+2*N-2*a)%(2*N)]);
        sum+=max(0,b-w);
    }
    return int((sum+(2*N*100-1))/(2*N*100));
}

int value(const Box &v) {
    long long key=0;
    for (int i=0;i<nvar;i++) key=key*(N+1)+v[i];
    auto it=values.find(key);
    if (it!=values.end()) return it->second;

    int val=(t.m==1 ? mass<1>(v) : t.m==2 ? mass<2>(v) :
             t.m==3 ? mass<3>(v) : mass<4>(v));
    int a=(t.kind==C)?v[0]:0;
    if (t.kind==C) {
        val+=shared[a];
    }
    for (int i=0;i<t.m;i++) {
        int b=v[i+offset];
        int mul=1+(i<t.q);
        val+=mul*gain[b];
        if (t.kind!=C) val+=fee[b];
        else {
            int shifted=(b+N-a)%N;
            val+=mul*gain[shifted]+min(fee[b],fee[shifted]);
        }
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
    // A minimum of two imbalance fees can change branch where
    // 2b-a is a multiple of pi/2. The shifted angle b-a can also cross
    // a cusp at a multiple of pi/2. Count only strict crossings.
    if (t.kind==C) for (int i=1;i<nvar;i++) {
        int y=2*p[i]-p[0]+N;
        int b=p[i]-p[0]+N;
        if ((y-w)/(N/2)!=(y+2*w-1)/(N/2)
          || (b-w)/(N/2)!=(b+w-1)/(N/2)) v+=(150000*w+N-1)/N;
    }
    return v+int((32000000LL*w*w+6500000LL+N*N-1)/(N*N));
}

// Each turn uses a lower bound throughout the box. Take the best
// matching of the (at most four) eligible neighbours.
int matching(const Box &p,int w) {
    int u[4],q[4],g[4][4]={},m=t.m;
    for (int i=0;i<m;i++) {
        u[i]=p[i+offset];
        q[i]=w;
    }
    int v=0;
    for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) {
        int a=u[i]-u[j]+N;
        int lo=a-q[j],hi=a+q[i];
        assert(0<=lo && lo<hi && hi<=2*N);
        int z=(lo/N!=(hi-1)/N ? 0 : min(turn[lo],turn[hi==2*N?0:hi]));
        g[i][j]=z;
        v=max(v,z);
    }
    if (m==4) v=max({v,g[0][1]+g[2][3],g[0][2]+g[1][3],g[0][3]+g[1][2]});
    return v;
}

bool ordered(const Box &p) {
    if ((t.kind==C) && p[0]>=N/4) return false;
    for (int i=1;i<t.m;i++)
        if (i!=t.q && p[i+offset]<p[i-1+offset]) return false;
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
int main() {
    read_tables();
    for (Task task:tasks) {
        t=task;
        offset=(t.kind==C);
        nvar=t.m+offset;
        calls=0;
        values.clear();
        for (int i=0;i<t.m;i++) {
            ratio[i]=(t.kind==C) ? (i>=t.q ? 2 : 0) : (i<t.q ? 1 : 0);
        }
        visit({},N);
        cout<<"LWC"[t.kind]<<' '<<t.m<<' '<<t.q
            <<" cap "<<t.cap<<" boxes "<<calls<<" samples "<<values.size()<<'\n';
    }
}
