// 062c. Two probabilities for a uniformly rotated orthonormal frame.
// Angles in radians times K. All checks and bounds use integer arithmetic.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
using std::max;
using std::min;
using I = std::int64_t;
using Wide = __int128;
constexpr I K = I(1)<<36, M = I(1)<<18;
struct Range { I lo, hi; };
Range circle, quarter, half;
I table[M+1];

// K atan(a/b) to within 64. Each downward-rounded power has
// error below 2. Twenty terms with error below 3 and tail below 1.
I small(I a,I b) {
    assert(a>=0 && 2*a<=b && b<=2*M);
    I term=K*a/b, sum=0;
    for(int j=0;j<20;++j) {
        sum+=(j%2?-1:1)*(term/(2*j+1));
        term=(term*a/b)*a/b;
    }
    return sum;
}
void setup(){
    // Machin's identity.
    I q=4*small(1,5)-small(1,239);
    quarter={q-320,q+320};
    half={2*quarter.lo,2*quarter.hi};
    circle={4*quarter.lo,4*quarter.hi};
    for(I i=0;i<=M;++i)
        table[i]=(2*i<=M ? small(i,M) : q-small(M-i,M+i));
}
Range cell(I j) {
    assert(0<=j && j<=M);
    return {max<I>(0,table[j]-384), min(quarter.hi,table[j]+384+K/M)};
}
Range root(I a,I b) {
    if(a<=0)return {0,0};
    if(a>=b)return quarter;
    // The floating point initial guess cannot affect the bounds.
    I j=I(M*std::sqrt(double(a)/b));
    assert(0<=j && j<=M);
    Wide h=Wide(a)*M*M;
    while(Wide(j)*j*b>h)--j;
    while(Wide(j+1)*(j+1)*b<=h)++j;
    assert(Wide(j)*j*b<=h && Wide(j+1)*(j+1)*b>h);
    return cell(j);
}
Range angle(I a,I b) {
    if(a==0)return {0,0};
    if(a<=b)return cell(I(Wide(M)*a/b));
    auto v=cell(I(Wide(M)*b/a));
    return {half.lo-v.hi,half.hi-v.lo};
}
I overlap(I a,I b,I h) {
    return max<I>(0,min({2*a,2*b,a+b-h}));
}
I portion(I a,I b,I g0,I g1,I h) {
    return overlap(a,b,g0)+overlap(a,b,h-g1);
}
// Grid d=i/N, t=j/N. Squared third coordinates a²=x/u, b²=y/v.
struct Grid {
    I x,u,y,v;
    Range g;
    Grid(I i,I j,I N) {
        x=N*N-i*i;u=N*N+j*j;
        y=x*j*j;v=u*N*N;
        g=angle(x*j,i*u);
    }
    Range first()const{return root(u-2*x,u);}
    Range second()const{return root(v-2*y,v);}
    static Range diagonal(I a,I b) {
        auto r=root(b-2*a,a);
        return {max<I>(0,quarter.lo-r.hi),min(quarter.hi,quarter.hi-r.lo)};
    }
    Range one()const{return diagonal(x,u);}
    Range two()const{return diagonal(y,v);}
};

Range bound(int which,I N) {
    assert(1<=N&&N<=32768);
    Wide l=0,h=0;
    I D=N*N;
    for(I i=0;i<N;++i) {
        if(which==8 && (5*(i+1)<2*N || 2*i*i>=D))continue;
        if(which==9 && 3*i*i>=D)continue;
        for(I j=0;j<N;++j) {
            I x=D-i*i, u=D+j*j, z=D-(i+1)*(i+1), w=D+(j+1)*(j+1);
            I low,high;
            if(which==8) {
                if(2*z>=w || x*(N+j+1)*(N+j+1)<=D*w)continue;
                Grid a(i,j,N), b(i+1,j+1,N);
                high=overlap(b.first().hi,b.second().hi,b.g.lo);
                low=z*(N+j)*(N+j)>D*u ?
                    overlap(a.first().lo,a.second().lo,a.g.hi) : 0;
            }else{
                if(2*z>=w || 3*x*(j+1)*(j+1)<=D*w)continue;
                Grid a(i,j,N), b(i+1,j+1,N), c(i+1,j,N), e(i,j+1,N);
                high=portion(a.one().hi,e.two().hi,c.g.lo,e.g.hi,half.lo);
                low=2*x<u ? portion(b.one().lo,c.two().lo,e.g.hi,c.g.lo,half.hi) : 0;
            }
            assert(0<=low&&low<=high&&high<=circle.hi);
            l+=I(Wide(low)*D/w);
            h+=I((Wide(high)*D+u-1)/u);
        }
    }
    // Return units of 10^-8. Use a pi enclosure in units of 10^-8.
    constexpr I U=100000000;
    I p=I(Wide(circle.lo)*U/K), q=I((Wide(circle.hi)*U+K-1)/K);
    // Keep numbers small by dividing l,h by K/N with outward rounding.
    I d=K/N;
    assert(K%N==0);
    Wide mul=Wide(which==8?12:24)*U*U*U;
    Wide bot=Wide(D)*N*q*q,top=Wide(D)*N*p*p;
    return {I(mul*(l/d)/bot),I((mul*((h+d-1)/d)+top-1)/top)};
}
// Extra checks. P is a specified gap followed by a cap with the same
// largest coordinate. G is the probability of two gaps, with any maxima.
void checks(){
    constexpr I N=I(1)<<20,U=100000000,D=N*N;
    Wide pl=0,ph=0,gl=0,gh=0;
    for(I i=0;i<N && 2*i*i<D;++i) {
        I a=i*i,b=(i+1)*(i+1);
        auto u=root(D-2*a,D), v=root(D-2*b,D);
        auto s=Grid::diagonal(a,D),t=Grid::diagonal(b,D);
        ph+=Wide(t.hi)*u.hi;
        gh+=Wide(max<I>(0,half.hi-2*v.lo))*u.hi;
        if(2*b<=D){
            pl+=Wide(s.lo)*v.lo;
            gl+=Wide(max<I>(0,half.lo-2*u.hi))*v.lo;
        }
    }
    Wide high=Wide(circle.hi)*circle.hi*N, low=Wide(circle.lo)*circle.lo*N;
    Range p{I(24*pl*U/high),I((24*ph*U+low-1)/low)};
    // Bound g = 3/sqrt(2)-2 by two consecutive grid points.
    I j=12132034;
    assert(2*(2*U+j)*(2*U+j) < 9*U*U);
    assert(2*(2*U+j+1)*(2*U+j+1) > 9*U*U);
    Range g{j-I((12*gh*U+low-1)/low),j+1-I(12*gl*U/high)};
    assert(p.lo>=2167577 && p.hi<=2167752);
    assert(g.lo>=1294868 && g.hi<=1295530);
    std::cout<<"P "<<p.lo<<" "<<p.hi<<"\nG "<<g.lo<<" "<<g.hi<<std::endl;
}
#ifndef KS_GAP_LIBRARY
int main() {
    setup();
    checks();
    for(int id:{8,9}) {
        auto a=bound(id,id==8?16384:32768);
        if(id==8)assert(a.lo>=3845457 && a.hi<=3850967);
        if(id==9)assert(a.lo>=680846 && a.hi<=683267);
        std::cout<<id<<" "<<a.lo<<" "<<a.hi<<std::endl;
    }
}
#endif
