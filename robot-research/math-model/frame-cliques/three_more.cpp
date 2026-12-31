// The finite covering test of 057q. Python supplies supports and frames.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
using namespace std;

using Frame = array<int,3>;
#ifdef NINE_LABELS
constexpr int M = NINE_LABELS, R = NINE_COLOURINGS;
#else
constexpr int M = 201, R = 307;
#endif
unsigned char ok[M][M][M];
unsigned block[3][9];

// Bit 9i+3j+k stands for the choice of slots i,j,k in three frames.
// Try deleting one pair of slots for each pair of frames.
bool cover(unsigned word) {
    for(unsigned a : block[0]) {
        unsigned w = word & ~a;
        if(__builtin_popcount(w)>6) continue;
        for(unsigned b : block[1]) {
            unsigned v = w & ~b;
            if(__builtin_popcount(v)>3) continue;
            for(unsigned c : block[2]) if(!(v & ~c)) return true;
        }
    }
    return false;
}

int main() {
    int m,h;
    assert(cin>>m>>h);
    assert(m==M && h>0);
    bitset<R> support[M];
    for(auto& p : support) assert(cin>>p);
    vector<Frame> frames(h);
    for(auto& f : frames) for(int& i : f) {
        assert(cin>>i);
        assert(i>=0 && i<M);
    }
    for(int i=0;i<M;i++) for(int j=0;j<M;j++) for(int k=0;k<M;k++)
        ok[i][j][k]=(support[i]&support[j]&support[k]).any();
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) for(int k=0;k<3;k++) {
        unsigned b=1u<<(9*i+3*j+k);
        block[0][3*i+j]|=b;
        block[1][3*i+k]|=b;
        block[2][3*j+k]|=b;
    }
    for(int i=0;i<h;i++) for(int j=i;j<h;j++) {
        // Count choices on the first two frames for each third slot.
        int count[M]{};
        for(int a : frames[i]) for(int b : frames[j])
            for(int z=0;z<M;z++) count[z]+=ok[a][b][z];
        if(*min_element(count,count+M)>3) continue;
        for(int k=j;k<h;k++) {
            const auto& f=frames[k];
            if(count[f[0]]+count[f[1]]+count[f[2]]>9) continue;
            unsigned word=0, bit=1;
            for(int a : frames[i]) for(int b : frames[j]) for(int c : f) {
                if(ok[a][b][c]) word|=bit;
                bit<<=1;
            }
            if(cover(word)) cout<<i<<" "<<j<<" "<<k<<"\n";
        }
    }
}
