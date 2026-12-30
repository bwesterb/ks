// Local upper bounds for 040d, using sample_many.py as standard input.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
using namespace std;

constexpr int N=4096;
constexpr int bit(int i) { return 1<<i; }
using Box=array<int,5>;
struct Task {
    // At a centre include first fixed blockers at 0 and possibly pi/2.
    // The second frame has one blocker at alpha for side 1, alpha+pi/2
    // for side 2, none for side 0. First -1 denotes a private ray with
    // a saturated centre blocker, plus a second private blocker if m=2.
    int first,side,m,q,cap;
    bool centre() const { return first>=0; }
    int z() const { return centre() ? first+(side!=0) : 0; }
    bool saturated() const { return centre() && z()+m+q==4; }
};
const Task tasks[]={
    {-1,0,1,1,152100},
    {-1,0,2,1,285960},
    {-1,1,2,1,265316},
    {0,0,3,0,412620},
    {1,0,2,0,444550},
    {1,0,3,0,605300},
    {1,1,0,0,307000},
    {1,2,0,0,307000},
    {1,1,1,0,474500},
    {1,2,1,0,474500},
    {1,1,1,1,538500},
    {1,2,1,1,538500},
    {1,1,2,0,596100},
    {1,2,2,0,596100},
    {2,0,0,0,307000},
    {2,0,1,0,424850},
    {2,0,1,1,470000},
    {2,0,2,0,607680},
    {2,1,0,0,459000},
    {2,1,1,0,600500}
};

// Upper H tables, lower mate envelope, and directed correction terms.
// Keep a second copy for periodic indexing.
int lo[2*N],hi[2*N];
int H[4][4*N],mate[2*N],fee[2*N],gain[2*N],shared[2*N],turn[2*N];
void read_tables() {
    int n;
    if (!(cin>>n) || n!=N) exit(2);
    for (auto &row:H) {
        for (int i=0;i<2*N;i++) cin>>row[i];
        copy(row,row+2*N,row+2*N);
    }
    for (int &v:mate) cin>>v;
    for (int i=0;i<N;i++) cin>>fee[i]>>gain[i]>>shared[i]>>turn[i]>>lo[i]>>hi[i];
    if (!cin) exit(2);
    for (int *p:{fee,gain,shared,turn,lo,hi}) copy(p,p+N,p+N);
}

Task t;
int ratio[4],nvar,offset;
long long calls;
unordered_map<long long,int> values;

// Upper sum over the 2N azimuth samples. Coord 0 at a centre is
// the second mate angle. Shared blockers use directions in the two
// mate frames as determined by first and side.
template<int M> int mass(const Box &v) {
    int a=t.centre()?v[0]:0;
    int *h[4];
    for (int i=0;i<M;i++) h[i]=H[ratio[i]]+2*N-2*v[i+offset];
    long long sum=0;
    for (int k=0;k<2*N;k++) {
        int b=0;
        for (int j=0;j<M;j++) b=max(b,h[j][k]);
        for (int j=0;j<t.first;j++) b=max(b,H[0][k+2*N-j*N]);
        if (t.centre() && t.side) b=max(b,H[0][k+2*N-2*a-(t.side-1)*N]);
        int w=mate[k];
        if (a) w=min(w,mate[(k+2*N-2*a)%(2*N)]);
        sum+=max(0,b-w);
    }
    return int((sum+(2*N*100-1))/(2*N*100));
}

int value(const Box &v) {
    long long key=0;
    for (int i=0;i<nvar;i++) key=key*(N+1)+v[i];
    auto it=values.find(key);
    if (it!=values.end()) return it->second;

    int val=(t.m==0 ? mass<0>(v) : t.m==1 ? mass<1>(v) :
             t.m==2 ? mass<2>(v) : mass<3>(v));
    int a=t.centre()?v[0]:0;
    if (t.centre()) {
        val+=shared[a];
        val+=t.z()*(fee[a]+gain[a]);
    }
    for (int i=0;i<t.m;i++) {
        int b=v[i+offset];
        int mul=1+(i<t.q);
        val+=mul*gain[b];
        if (!t.centre()) {
            val+=fee[b];
            if (i<t.q) val+=int((2625LL*hi[b]+999999)/1000000);
        }
        else {
            int shifted=(b+N-a)%N;
            val+=mul*gain[shifted]+min(fee[b],fee[shifted]);
            // Recover the part of the fourth harmonic that depends on
            // both angles. For the affine term we use an upper bound
            // obtained by omitting the positive-part truncation.
            long long u=max({0,lo[b]-hi[shifted],lo[shifted]-hi[b]});
            val-=int(mul*820*u*u/1000000000000LL);
            if (t.saturated() && i>=t.q)
                val+=525-int(1312LL*(lo[b]+lo[shifted])/1000000);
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
    if (t.centre()) for (int i=1;i<nvar;i++) {
        int y=2*p[i]-p[0]+N;
        int b=p[i]-p[0]+N;
        if ((y-w)/(N/2)!=(y+2*w-1)/(N/2)
          || (b-w)/(N/2)!=(b+w-1)/(N/2)) v+=(150000*w+N-1)/N;
    }
    return v+int((27000000LL*w*w+3000000LL+N*N-1)/(N*N));
}

// Each turn uses a lower bound throughout the box. Take the best
// matching of the (at most four) eligible neighbours.
int matching(const Box &p,int w) {
    int u[4],q[4],g[4][4]={},m=t.m+t.z();
    for (int i=0;i<m;i++) {
        if (i<t.first) { u[i]=i*N/2; q[i]=0; }
        else if (i<t.z()) { u[i]=p[0]+(t.side-1)*N/2; q[i]=w; }
        else { u[i]=p[i-t.z()+offset]; q[i]=w; }
    }
    int v=0;
    for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) {
        if (j<t.first) continue;  // orthogonal pair from the first frame
        int a=u[i]-u[j]+N;
        int L=a-q[j],R=a+q[i];
        assert(0<=L && L<R && R<=2*N);
        int z=(L/N!=(R-1)/N ? 0 : min(turn[L],turn[R==2*N?0:R]));
        g[i][j]=z;
        v=max(v,z);
    }
    if (m==4) v=max({v,g[0][1]+g[2][3],g[0][2]+g[1][3],g[0][3]+g[1][2]});
    return v;
}

bool ordered(const Box &p) {
    if (t.centre() && p[0]>=N/4) return false;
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
        assert(0<=t.m && t.m<=3 && t.m+t.q+t.z()<=4);
        offset=t.centre();
        nvar=t.m+offset;
        calls=0;
        values.clear();
        for (int i=0;i<t.m;i++) {
            ratio[i]=t.centre() ? (!t.saturated() && i>=t.q ? 2 : 0)
                                : (t.side && i>=t.q ? 3 : 0);
        }
        visit({},N);
        cout<<t.first<<' '<<t.side<<' '<<t.m<<' '<<t.q
            <<" cap "<<t.cap<<" boxes "<<calls<<" samples "<<values.size()<<'\n';
    }
}
