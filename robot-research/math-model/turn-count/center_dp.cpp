// Cyclic gap sums in 057y. Use the directed samples of centers_grid.py.
#include <algorithm>
#include <cassert>
#include <iostream>

using namespace std;
constexpr int n=128, len=2*n, scale=100, none=-1000000000;
int low[n+1],high[n+1],price[n+1],share[n+1],mark[len];
int weight[len][len+1],path[4][len][len+1],peak[6][5];

// Split [i,i+d] at the mates of A, B or both.
int arc(int i,int d,int shift,int mask,const int* f) {
    int a=i,b=i+d,v=0;
    for (int p=0;p<=b;p+=n) for (int k=0;k<2;++k) {
        int h=p+shift*k;
        if ((mask>>k&1) && a<h && h<b) {
            assert(h-a<=n);
            v+=f[h-a];
            a=h;
        }
    }
    assert(b-a<=n);
    return v+f[b-a];
}
void compute(int shift) {
    for (int i=0;i<len;++i) {
        mark[i]=price[i%n]+price[(i+len-shift)%n];
        for (int d=0;d<=len;++d)
            path[0][i][d]=weight[i][d]=arc(i,d,shift,1,high)
                +arc(i,d,shift,2,high)-arc(i,d,shift,3,low);
    }
    // Insert k extra marks (ties allowed) in a gap from i of length d.
    for (int k=1;k<=3;++k) for (int i=0;i<len;++i) {
        int* target=path[k][i];
        fill(target,target+len+1,none);
        for (int a=0;a<=len;++a) {
            int p=(i+a)%len;
            int v=weight[i][a]+mark[p];
            for (int d=a;d<=len;++d)
                target[d]=max(target[d],v+path[k-1][p][d-a]);
        }
    }
}
int main() {
    int N,Q,correction,base;
    cin>>N>>Q>>correction>>base;
    if (!cin || N!=n || Q!=scale) return 1;
    for (int i=0;i<=n;++i)
        if (!(cin>>low[i]>>high[i]>>price[i]>>share[i])) return 1;
    for (auto& row:peak) fill(row,row+5,none);
    for (int h=0;h<=n/2;++h) {
        compute(h);
        int constant=base+2*(high[h]+high[n-h])+share[h]+correction;
        // No marked mate. Start the cyclic order at any extra mark.
        for (int i=0;i<len;++i) for (int m=2;m<=4;++m)
            peak[0][m]=max(peak[0][m],constant+mark[i]+path[m-1][i][len]);
        // Place marked mates in fixed positions and convolve their gaps.
        int pos[4]={0,h,n,n+h};
        for (int mask=1;mask<16;++mask) {
            int p[5],z=0;
            for (int j=0;j<4;++j) if (mask>>j&1) p[z++]=pos[j];
            p[z]=p[0]+len;
            int total[4]={0,none,none,none};
            for (int j=0;j<z;++j) {
                for (int a=4-z;a>=0;--a) {
                    int best=none;
                    for (int k=0;k<=a;++k) if (total[a-k]!=none)
                        best=max(best,total[a-k]+path[k][p[j]][p[j+1]-p[j]]);
                    total[a]=best;
                }
            }
            // Row 5 distinguishes two shared mates in the same base.
            int ix=(mask==5 || mask==10) ? 5 : z;
            for (int m=max(0,2-z);m<=4-z;++m)
                peak[ix][m]=max(peak[ix][m],constant+z*price[h]+total[m]);
        }
    }
    int limits[6]={16700,13650,7600,4200,-3100,11400};
    for (int ix=0;ix<=5;++ix) {
        int z=ix==5?2:ix;
        for (int m=max(0,2-z);m<=4-z;++m) {
            int bound=(peak[ix][m]+scale-1)/scale;
            int saved=2*27850+5100*(2*m+z-4)+3150*m-bound;
            cout<<"z "<<z<<(ix==5?" same":"")<<" m "<<m
                <<" score "<<bound<<" saving "<<saved<<'\n';
            if (saved<limits[ix]) return 1;
        }
    }
}
