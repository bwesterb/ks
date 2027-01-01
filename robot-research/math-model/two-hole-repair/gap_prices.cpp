// 107e. Check prices for each angular bin and every vertex slot pattern.
// All calculations use integers, with a unit of one trillionth.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;

using I=long long;
constexpr I U=1000000, INF=1LL<<55; // U trillionths per millionth
constexpr int N=1440, M=960, K=14;
constexpr int threshold[K]={20,19,18,17,16,15,14,12,10,8,6,4,2,0};
using Row=array<I,N>;
using Price=array<Row,K>;

struct Table {
    int data[M+1][M+1];
    void read(ifstream &f) {
        for (auto &row:data) for (int &a:row) {
            assert(f>>a);
            assert(0<=a && a<1000000000);
        }
    }
    I at(int a,int b) const {
        return 1000LL*data[min(a,M)][min(b,M)];
    }
};

Table ss[9],ll[9],leaf[5]; // SS and LS both use ss in a forward comparison
I q[N+1];
Row change,slackL,slackS;
Price L,S,P;              // LL, SS, and the long contribution on mixed pairs
Row J,Pfar;               // short contribution on mixed pairs, remote endpoint

void read_tables(char **args) {
    ifstream arcs(args[1]),curve(args[2]),pairs(args[3]),close(args[4]),
             full(args[5]),tiny(args[6]);
    for (int i=0; i<=N; ++i) {
        int a,b;
        I c;
        assert(arcs>>a>>q[i] && a==i);
        assert(curve>>b>>c && b==16*i);
        if (i<N) change[i]=min(400*U,c*1000);
    }
    ss[0].read(pairs);
    ll[0].read(pairs);
    for (int j=8; j>0; --j) {
        ss[j].read(close);
        ll[j].read(close);
    }
    leaf[0].read(full);
    for (int j=4; j>0; --j) leaf[j].read(tiny);
}

I slack(int h,int j) {
    int i=16*h,z=j>=i ? j : j+1,e=z>=i ? 1 : -1;
    return max(0LL,q[i]-2-q[z]+abs(z-i)*(q[i+e]-q[i]-2));
}

I restore(int j,int a,int b) {
    if (a<160 || b>=M || j==13) return 0;
    return leaf[max(0,j-8)].at(a,b);
}

I win(const Table *r,int j,int a,int b) {
    if (j>8 || a>=M || b>=M) return 0;
    return r[j].at(a,b);
}

// Construct two one-variable prices with sum below the two-direction gain.
// Test every resulting inequality explicitly, independent of the recipe.
void symmetric(Price &f,const Table *r,Row initial) {
    I twice=INF;
    for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
        twice=min(twice,initial[a]+initial[b]+win(r,0,a,b)+win(r,0,b,a));
    assert(twice>0);
    for (int a=0; a<N; ++a) f[0][a]=twice/2-initial[a];

    for (int j=1; j<=9; ++j) {
        f[j]=f[j-1];
        for (int k=0; k<j; ++k)
            for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
                f[j][a]=min(f[j][a],win(r,j,a,b)+win(r,k,b,a)-f[k][b]);
        Row loss{};
        for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
            loss[a]=max(loss[a],f[j][a]+f[j][b]-win(r,j,a,b)-win(r,j,b,a));
        for (int a=0; a<N; ++a) f[j][a]-=(loss[a]+1)/2;
    }
    for (int j=10; j<K; ++j) f[j]=f[9];
    for (int j=0; j<=9; ++j) for (int k=0; k<=j; ++k)
        for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
            assert(f[j][a]+f[k][b]<=win(r,j,a,b)+win(r,k,b,a));
}

void prices() {
    Row il,is,im;
    for (int i=0; i<N; ++i) {
        I x=i-720,y=i-480;
        slackL[i]=slack(45,i);
        slackS[i]=slack(30,i);
        il[i]=min(200*U,8*x*U/16+8*x*x*U/(5*256));
        is[i]=min(150*U,-11*y*U/32+slackS[i]/20);
        im[i]=min(850*U,-22*x*U/16+31*x*x*U/(10*256));
    }
    symmetric(L,ll,il);
    symmetric(S,ss,is);
    J.fill(INF);
    for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
        J[b]=min(J[b],restore(0,a,b)+win(ss,0,a,b)+im[a]);

    for (int j=0; j<K; ++j) {
        if (j==0) P[j].fill(INF);
        else P[j]=P[j-1];
        for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
            P[j][a]=min(P[j][a],restore(j,a,b)+win(ss,j,a,b)-J[b]);
    }
    Pfar=P[0];
    for (int a=0; a<N; ++a) for (int b=0; b<N; ++b)
        Pfar[a]=min(Pfar[a],restore(0,a,b)-J[b]);

    for (int j=0; j<K; ++j) for (int a=0; a<N; ++a) {
        if (j) {
            assert(L[j][a]<=L[j-1][a] && S[j][a]<=S[j-1][a]);
            assert(P[j][a]<=P[j-1][a]);
        }
        assert(L[j][a]>=-850*U && P[j][a]>=-850*U);
        for (int b=0; b<N; ++b) {
            assert(P[j][a]+J[b]<=restore(j,a,b)+win(ss,j,a,b));
            assert(Pfar[a]+J[b]<=restore(0,a,b));
        }
    }
}

I D[3][3]={{0,6013*U/10,4756*U/10},
           {-6013*U/10,0,242*U},
           {-4756*U/10,-242*U,0}};

I high(int i,int j) { return D[i][j]+(j==2 ? 4887*U/10 : 0); }
I low(int i,int j) { return D[i][j]+(j<2 ? 107*U : 0)+(j==0 ? 461*U/10 : 0); }

int cls[N];
Row normalL[5],normalS[5],outerS[5],mixedEnd[5],long5[3][3][K];

void costs() {
    // At a gap t pay for any losses on the adjacent gaps:
    // dS for a short neighbour, dL for either type, dE for a long neighbour.
    I dS[K]{},dL[K]{},dE[K]{};
    for (int j=0; j<K; ++j) {
        I lp=0,sp=0,mp=0,remote=0;
        for (int a=0; a<N; ++a) {
            lp=max(lp,L[0][a]-L[j][a]);
            sp=max(sp,S[0][a]-S[j][a]);
            mp=max(mp,P[0][a]-P[j][a]);
            remote=max(remote,P[0][a]-(j<=8 ? P[j][a] : Pfar[a]));
        }
        I lost=threshold[j]<19 ? 200*U : 0;
        dS[j]=4*sp;
        dL[j]=4*max({lp,sp,mp})+lost;
        dE[j]=2*max(lp,mp)+2*max(lp,remote)+lost;
    }
    for (int a=0; a<N; ++a) {
        int j=0;
        while (a<16*threshold[j]) ++j;
        cls[a]=j;
        for (int k=0; k<=4; ++k) {
            normalL[k][a]=slackL[a]+change[a]-2*dL[j]+(4-k)*L[0][a]+k*P[0][a];
            normalS[k][a]=slackS[a]-2*dS[j]+(4-k)*S[0][a]+k*J[a];
            outerS[k][a]=normalS[k][a]+dS[j];
            mixedEnd[k][a]=outerS[k][a]-dE[j];
        }
        // At degree five read the actual neighbouring short bin class.
        // Parameter x is the opposite slot number at the near end, y at
        // the remote end. The other long gap still covers its own losses.
        for (int x=0; x<3; ++x) for (int y=0; y<3; ++y)
            for (int z=0; z<K; ++z) {
                I free=threshold[z]>=19 ? change[a] : change[a]/2;
                long5[x][y][z][a]=slackL[a]-2*dL[j]+free+(x+y)*L[z][a]
                                  +(2-x)*P[z][a]+(2-y)*(z<=8 ? P[z][a] : Pfar[a]);
            }
    }
}

I longHalf[5][5],shortHalf[5][5][5],outerTable[5][5][5][K][K];
I middle[5][N+1];

void halves() {
    for (int x=0; x<5; ++x) for (int y=0; y<5; ++y) {
        I &c=longHalf[x][y];
        c=INF;
        for (int i=0; i<N; ++i) c=min(c,normalL[x][i]+normalL[y][N-1-i]);
    }
    for (int y=0; y<5; ++y) for (int i=0; i<=N; ++i) {
        I &c=middle[y][i];
        c=INF;
        for (int j=max(0,N-2-i); j<=min(N-1,N-i); ++j) c=min(c,normalS[y][j]);
    }
    for (int x=0; x<5; ++x) for (int y=0; y<5; ++y) for (int z=0; z<5; ++z) {
        I &c=shortHalf[x][y][z];
        c=INF;
        auto &table=outerTable[x][y][z];
        for (auto &row:table) for (I &u:row) u=INF;
        for (int i=0; i<N; ++i) for (int k=0; k<N && k<=N-i; ++k) {
            I v=middle[y][i+k];
            c=min(c,normalS[x][i]+v+normalS[z][k]);
            I &w=table[cls[i]][cls[k]];
            w=min(w,outerS[x][i]+v+outerS[z][k]);
        }
    }
}

void check_regular() {
    I best4=INF,best5=INF,best6=INF;
    for (int a=0; a<3; ++a) for (int b=0; b<3; ++b) for (int c=0; c<3; ++c) {
        I pair[K][K];
        for (int j=0; j<K; ++j) for (int k=0; k<K; ++k) {
            I &v=pair[j][k];
            v=INF;
            for (int i=0; i<N; ++i)
                v=min(v,long5[a][b][j][i]+long5[c][b][k][N-1-i]);
        }
        for (int d=0; d<3; ++d) {
            best4=min(best4,longHalf[4-a-b][4-b-c]+longHalf[4-c-d][4-d-a]
                           -low(2,a)-low(2,b)-low(2,c)-low(2,d));
            for (int e=0; e<3; ++e) {
                // Slots d,e cannot both be paired to the remaining slot b.
                if (d!=1 || e!=1) {
                    I di=D[1][a]+D[2][b]+D[1][c]+D[0][d]+D[0][e];
                    auto &s=outerTable[a+e][d+e][c+d];
                    for (int j=0; j<K; ++j) for (int k=0; k<K; ++k)
                        best5=min(best5,pair[j][k]+s[j][k]-di);
                }
                for (int f=0; f<3; ++f)
                    best6=min(best6,shortHalf[a+b][b+c][c+d]+shortHalf[d+e][e+f][f+a]
                                   -high(0,a)-high(0,b)-high(0,c)
                                   -high(0,d)-high(0,e)-high(0,f));
            }
        }
    }
    cout<<"Regular minima "<<best4<<" "<<best5<<" "<<best6<<"\n";
    assert(best4>=1473*U && best5>=1817*U && best6>=639*U);
}

void irregular() {
    // These crude bounds include split 1+j. The single gap has its
    // own allowance, instead of tangent slack, and uses no free change.
    for (auto &row:longHalf) for (I v:row) assert(v>=0);
    for (auto &a:shortHalf) for (auto &b:a) for (I v:b) assert(v>=0);
    I internal=INF,outside=INF,pair=INF,three=INF;
    for (int a=0; a<3; ++a) for (int b=0; b<3; ++b) {
        assert(max({D[a][b],low(a,b),high(a,b)})<=1000*U);
        for (int i=0; i<N; ++i) {
            internal=min(internal,normalS[a+b][i]-high(0,a)/2-high(0,b)/2);
            outside=min(outside,mixedEnd[a+b][i]-high(1,a)/2-high(0,b)/2);
        }
        for (int c=0; c<3; ++c) {
            pair=min(pair,longHalf[4-a-b][4-b-c]-high(1,a)/2-high(2,b)-high(1,c)/2);
            for (int d=0; d<3; ++d)
                three=min(three,shortHalf[a+b][b+c][c+d]
                                -high(0,a)/2-high(0,b)-high(0,c)-high(0,d)/2);
        }
    }
    cout<<"Other minima "<<internal<<" "<<outside<<" "<<pair<<" "<<three<<"\n";
    assert(internal>=0 && outside>=-400*U && pair>=-500*U && three>=0);
    I a=2*q[720],b=3*q[480];
    assert(2*a-b-q[N]>=16155*U);
    assert(b-a-q[480]+480*(q[481]-2-q[480])>=3000*U);
    assert(36*a+24*b==3045906461448LL);
}

int main(int argc,char **argv) {
    assert(argc==7);
    read_tables(argv);
    prices();
    costs();
    halves();
    check_regular();
    irregular();
}
