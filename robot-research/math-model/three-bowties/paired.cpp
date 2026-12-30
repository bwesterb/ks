// Private-ray bounds in 042c. Adapted from 040c check_tangent.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
using namespace std;

constexpr int N=4096, cut=3*N/64;
constexpr int reserve_fee=5700, price=20644;
using Box=array<int,4>;

int H[4][4*N],mate[2*N],fee[2*N],gain[2*N],turn[2*N];
void read_tables() {
    int n;
    if (!(cin>>n) || n!=N) exit(2);
    for (auto &row:H) {
        for (int i=0;i<2*N;i++) cin>>row[i];
        copy(row,row+2*N,row+2*N);
    }
    for (int &v:mate) cin>>v;
    for (int i=0;i<N;i++) cin>>fee[i]>>gain[i]>>turn[i];
    if (!cin) exit(2);
    for (int *p:{fee,gain,turn}) copy(p,p+N,p+N);
}

string label;
int m,cap;
long long calls;
unordered_map<long long,int> values;

int ratio(char c) {
    switch(c) {
    case 'b':return 1;
    case 'r':return 2;
    case 't':return 3;
    default:return 0;
    }
}

template<int M> int mass(const Box &v) {
    int *h[M];
    for (int i=0;i<M;i++) h[i]=H[ratio(label[i])]+2*N-2*v[i];
    long long sum=0;
    for (int k=0;k<2*N;k++) {
        int b=h[0][k];
        for (int j=1;j<M;j++) b=max(b,h[j][k]);
        sum+=max(0,b-mate[k]);
    }
    return int((sum+(2*N*100-1))/(2*N*100));
}

// Upper value at a corner before subtracting the matching.
int value(const Box &v) {
    long long key=0;
    for (int i=0;i<m;i++) key=key*(N+1)+v[i];
    auto it=values.find(key);
    if (it!=values.end()) return it->second;
    int val=m==1 ? mass<1>(v) : m==2 ? mass<2>(v) : m==3 ? mass<3>(v) : mass<4>(v);
    for (int i=0;i<m;i++) {
        char c=label[i];
        val+=(1+(c=='a'||c=='b'))*gain[v[i]];
        val+=max(0,fee[v[i]]-(c=='d'?reserve_fee:0));
    }
    values.emplace(key,val);
    return val;
}

int upper(const Box &p,int w) {
    int v=-1000000;
    for (int mask=0;mask<(1<<m);mask++) {
        Box a=p;
        for (int i=0;i<m;i++) if (mask>>i&1) a[i]+=w;
        v=max(v,value(a));
    }
    return v+int((18000000LL*w*w+3000000LL+N*N-1)/(N*N));
}

// Each turn uses a lower bound throughout the box.
int matching(const Box &p,int w) {
    int g[4][4]={},v=0;
    for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) {
        int a=p[i]-p[j]+N;
        int L=a-w,R=a+w;
        assert(0<=L && L<R && R<=2*N);
        int z=L/N!=(R-1)/N ? 0 : min(turn[L],turn[R==2*N?0:R]);
        z=max(0,z-reserve_fee*((label[i]=='d')+(label[j]=='d')));
        g[i][j]=z;
        v=max(v,z);
    }
    if (m==4) v=max({v,g[0][1]+g[2][3],g[0][2]+g[1][3],g[0][3]+g[1][2]});
    return v;
}

bool allowed(const Box &p,int w) {
    bool pair=(m==3 && label[0]!='b');
    if (m==3 && !pair && p[0]>=cut) return false;
    if (pair && (p[0]>=N/2 || p[1]>=N/2)) return false;
    if (pair && label[1]=='b' && (p[1]+w<=cut || p[1]>=N/2-cut)) return false;
    for (int i=1;i<m;i++)
        if (!(pair && i==2) && label[i]==label[i-1] && p[i]<p[i-1]) return false;
    return true;
}

void visit(const Box &p,int w) {
    ++calls;
    if (w<=N/4 && upper(p,w)-matching(p,w)<=cap) return;
    if (w==1) {
        cerr<<"Unresolved box "<<label<<" upper "<<upper(p,w)-matching(p,w);
        for (int i=0;i<m;i++) cerr<<' '<<p[i];
        cerr<<'\n';
        exit(1);
    }
    w/=2;
    for (int mask=0;mask<(1<<m);mask++) {
        Box a=p;
        for (int i=0;i<m;i++) if (mask>>i&1) a[i]+=w;
        if (allowed(a,w)) visit(a,w);
    }
}

void run(string name,int limit) {
    label=name;
    m=int(label.size());
    cap=limit;
    for (char c:label) {
        if (c=='a') cap-=3100;
        if (c=='b') cap+=43400;
        if (c=='t') cap+=price;
        if (c=='r') cap-=price;
    }
    calls=0;
    values.clear();
    visit({},N);
    cout<<label<<" cap "<<cap<<" boxes "<<calls<<" samples "<<values.size()<<endl;
}

int main() {
    read_tables();
    run("r",152100);
    for(string name:{"nn","bn","bb","na","nr","rr","ra","rb"}) run(name,289060);
    for(string pair:{"tt","td","dd","tb","db"})
        for(char end:string("nrb")) {
            if (pair[1]=='b' && end=='b') continue;
            run(pair+end,333980);
        }
    for(string name:{"bnn","bnr","brr"}) run(name,333980);
    for(string name:{"tttt","dttt","ddtt","dddt","dddd","bnnn","nnnn"}) run(name,378900);
}
