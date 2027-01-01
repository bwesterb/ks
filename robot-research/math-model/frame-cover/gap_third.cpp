// Upper bound for the flagged-edge probability in 062f.
#define KS_GAP_LIBRARY
#include "gap_angles.cpp"

int main() {
    setup();
    constexpr I N=1024, D=N*N;
    Wide count=0;
    for (I i=0; 3*i*i<D; ++i) {
        I width=quarter.hi-root(D-2*(i+1)*(i+1),D).lo;
        for (I j=0; j<N; ++j) {
            I hi=j+1, num=(D-i*i)*hi*hi, denom=D*(D+hi*hi);
            if (3*num<=denom) continue;
            I side=Grid::diagonal(num,denom).hi;
            I dist=angle(i*j,D).lo;
            I length=overlap(width,side,dist);
            count+=Wide(length)*D/(D+j*j)+1;
        }
    }
    Wide den=Wide(circle.lo)*circle.lo*D;
    Wide val=24*count*100000000*K;
    I upper=I((val+den-1)/den);
    std::cout<<"Upper bound in units of 1e-8: "<<upper<<'\n';
    assert(upper<=175300);
    assert(77*5018771+75*upper<400000000);
}
