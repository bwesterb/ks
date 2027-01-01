// Upper bound on the chance that three conflicts form two bases and a bridge.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>

using I = std::int64_t;
using Wide = __int128;
constexpr I D = I(1)<<18, F = I(1)<<32, B = 1024;
static I grid[B+2][B+2];

I root(I x) {
    I r = I(std::sqrt(double(x)));
    while (r*r > x) --r;
    while ((r+1)*(r+1) <= x) ++r;
    return r;
}

struct Interval { I l,h; };
struct Side { Interval range[2]; };

// Inputs scaled by D except for norm2, scaled by D^2.
Side possible(Interval p, Interval q, Interval u, Interval v, I norm2) {
    I r = root(norm2);
    I a = r*(D-u.h);
    I b = q.h*(D+u.h)+v.h*(D-p.l);
    I c = D*(q.h+v.h-p.l-u.l);
    I d = r*(u.l+v.l);
    // Keep tan in [a/b,c/d] or [d/c,b/a], separately.
    return {{{B*a/b,std::min(B-1,B*c/d)}, {B*d/c,std::min(B-1,B*b/a)}}};
}

I upper(I n) {
    assert(n==256);
    for(auto& row:grid) std::fill_n(row,B+2,0);
    I step = D/(2*n);
    for (I i=0;i<n;++i) for (I j=0;j<n;++j) {
        Interval p{i*step,(i+1)*step}, u{j*step,(j+1)*step};
        I g=p.l*u.l, h=p.h*u.h;
        for (I k=0;k<n;++k) {
            // q = 1 - w p u, v = (1-p u)/q.
            Interval q{D-(h*(k+1)+n*D-1)/(n*D),D-g*k/(n*D)};
            I lo=n*D*D-k*h, hi=n*D*D-(k+1)*g;
            Interval v{(n*(D*D-h)*D)/lo,(n*(D*D-g)*D+hi-1)/hi};
            assert(q.l>=3*D/4 && v.l>=3*D/4);
            I r2=D*D+p.l*p.l+q.l*q.l;
            I s2=D*D+u.l*u.l+v.l*v.l;
            Side left=possible(p,q,u,v,r2), right=possible(u,v,p,q,s2);
            Wide den=Wide(q.l)*r2*s2;
            I mass=I((Wide(F)*h*D*D*D+den-1)/den);
            for (auto x:left.range) if (x.l<=x.h)
            for (auto y:right.range) if (y.l<=y.h) {
                grid[x.l][y.l]+=mass;
                grid[x.h+1][y.l]-=mass;
                grid[x.l][y.h+1]-=mass;
                grid[x.h+1][y.h+1]+=mass;
            }
        }
    }
    I best=0;
    for (I i=0;i<B;++i) for (I j=0;j<B;++j) {
        if (i) grid[i][j]+=grid[i-1][j];
        if (j) grid[i][j]+=grid[i][j-1];
        if (i && j) grid[i][j]-=grid[i-1][j-1];
        assert(grid[i][j]>=0);
        best=std::max(best,grid[i][j]);
    }
    Wide den=Wide(16)*986*n*n*n*F;
    return I((Wide(1200)*best*100000000+den-1)/den);
}

int main() {
    I probability=upper(256);
    std::cout << "Upper bound per bridge in units of 1e-8: " << probability << '\n';
    assert(probability<=28900);
    assert(77*5018771+300*28900<400000000);
    assert(78*5018771+214*28900<400000000);
    assert(79*5018771+116*28900<400000000);
}
