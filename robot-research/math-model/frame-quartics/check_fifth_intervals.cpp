// Exact interval tests for the six remaining source patterns in 101x.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using I64 = std::int64_t;
using Wide = __int128;
constexpr I64 Q = I64(1) << 28;
struct I {
    I64 a, b;
    constexpr I(I64 lo = 0, I64 hi = 0) : a(lo), b(hi) {
        assert(-100*Q <= a && a <= 100*Q && -100*Q <= b && b <= 100*Q);
    }
};
constexpr I one{Q,Q};
constexpr I two{2*Q,2*Q};
constexpr I three{3*Q,3*Q};
constexpr I pmin{Q*644/1000,Q};

I operator-(I x) { return {-x.b,-x.a}; }
I operator+(I x, I y) { return {x.a+y.a,x.b+y.b}; }
I operator-(I x, I y) { return x+(-y); }
I64 down(Wide n) { return n >= 0 ? n/Q : -((-n+Q-1)/Q); }
I64 up(Wide n) { return -down(-n); }

I operator*(I x, I y) {
    auto [a,b] = std::minmax({Wide(x.a)*y.a,Wide(x.a)*y.b,Wide(x.b)*y.a,Wide(x.b)*y.b});
    return {down(a),up(b)};
}

I absval(I x) {
    return {std::max({I64(0),x.a,-x.b}),std::max(x.b,-x.a)};
}

I sq(I x) {
    x = absval(x);
    return x*x;
}

// The floating point guesses for floors in root and unit are corrected exactly.
I64 root(I64 v) {
    if (v <= 0) return 0;
    I64 x = std::sqrt(double(v));
    assert(0 <= x && x < 8*Q);
    while (x*x > v) --x;
    while ((x+1)*(x+1) <= v) ++x;
    return x;
}

I sqrtI(I v) {
    assert(v.b >= 0 && v.b < 32*Q);
    return {root(v.a*Q),root(v.b*Q)+1};
}

I other(I v) {
    auto [x,y] = sqrtI(one-sq(v));
    return {x,std::min(Q,y)};
}

// Exact floor of Q*a/sqrt(a^2+b^2) at nonnegative integers a,b.
I64 unit(I64 a, I64 b, I64 fallback) {
    assert(a >= 0 && b >= 0 && a <= 2*Q && b <= 2*Q);
    I64 s = a*a+b*b;
    if (!s) return fallback;
    I64 x = double(a)*Q/std::sqrt(double(s));
    assert(0 <= x && x <= 2*Q);
    Wide lim = Wide(a)*a*Q*Q;
    while (Wide(x)*x*s > lim) --x;
    while (Wide(x+1)*(x+1)*s <= lim) ++x;
    return x;
}

I ratio(I r, I C) {
    I D = sq(C)+sq(r)*sq(other(C));
    I n = other(r)*C*other(C);
    return {unit(n.a,D.b,0),std::min(Q,unit(n.b,D.a,Q)+1)};
}

using Box = std::array<I,6>;

bool T(I t, I x, I y) {
    return (sq(t)+sq(x)+sq(y)+two*t*x*y).a <= Q;
}

// Bits 0 to 3 of cases are patterns 11, 12, 15, 21 in that order.
int links(Box& q, int neg, int cases) {
    auto [r,c,W,Z,b,v] = q;
    I tb = ratio(r,W), tv = ratio(c,Z);
    b = {std::max({tb.a,b.a,Q/3}),std::min(tb.b,b.b)};
    v = {std::max({tv.a,v.a,Q/3}),std::min(tv.b,v.b)};
    if (b.a > b.b || v.a > v.b) return 0;
    b.a = std::max(b.a,pmin.a-(v*c).b);
    v.a = std::max(v.a,pmin.a-(b*r).b);
    if (b.a > b.b || v.a > v.b) return 0;
    q[4] = b;
    q[5] = v;
    I a = other(b), u = other(v), s = other(r), d = other(c);
    I w = other(W), z = other(Z);
    if (neg&1) r = -r;
    if (neg&2) c = -c;
    if (neg&4) {
        d = -d;
        z = -z;
    }
    I t = s*d;
    if ((a*v*c+b*u*r+b*v*t).b < pmin.a) return 0;
    I h = r*Z+s*z, k = s*w, m = z*w;
    if ((cases&1) && !T(t,b,a*c+b*t)) cases ^= 1;
    if ((cases&2) && !T(h,b,b*h)) cases ^= 2;
    if ((cases&4) && !T(m,b*h,a*W+b*k)) cases ^= 4;
    if ((cases&8) && !T(m,h,k)) cases ^= 8;
    return cases;
}

// Bits 0, 1 are 13_01001 and 13_01011.
int hexagon(Box q, int neg, int cases) {
    auto [a,r,c,l,unused1,unused2] = q;
    I b = other(a), d = other(c), v = other(r);
    if ((sq(r)+sq(a)+three*sq(r)*sq(a)).a > Q) return 0;
    if ((cases&1) && (sq(c)+sq(b)+three*sq(c)*sq(b)).a > Q) cases ^= 1;
    if (!cases) return 0;
    l = two*l-one;
    I z = d*v, k = sqrtI(z*(one-sq(l)));
    if (neg) k = -k;
    I g = r*(one-l)+k*c*v;
    I h = c*(one+l)+k*d*r;
    I x = one+z+l*(one-z);
    I n2 = two*(one+z)+two*(one-z)*sq(l)+sq(k)*(one-sq(z));
    if (sq(a*absval(g)+b*absval(h)).b < (sq(pmin)*n2).a) return 0;
    if ((cases&2) && sq(h+c*x).a > (sq(d)*(n2-sq(x))).b) cases ^= 2;
    return cases;
}

I64 nodes;
int maxdepth;

void test(Box box, int neg, int cases, int depth, bool hex) {
    ++nodes;
    maxdepth = std::max(maxdepth, depth);
    int left = hex ? hexagon(box,neg,cases) : links(box,neg,cases);
    if (!left) return;
    int i = depth%4;
    if (!hex) {
        I64 best = 0;
        for (int j = 0; j < 6; ++j) {
            I64 width = box[j].b-box[j].a;
            I64 cost = (j < 4 ? 4 : 1)*width;
            if (width > 1 && cost > best) {
                i = j;
                best = cost;
            }
        }
    }
    I64 low = box[i].a, high = box[i].b, mid = (low+high)/2;
    assert(low < mid && mid < high);
    box[i].b = mid;
    test(box,neg,left,depth+1,hex);
    box[i] = {mid,high};
    test(box,neg,left,depth+1,hex);
}
}

int main() {
    for (bool hex : {false,true}) for (int neg = 0; neg < (hex ? 2 : 8); ++neg) {
        Box q;
        q.fill({0,Q});
        nodes = maxdepth = 0;
        test(q,neg,hex ? 3 : 15,0,hex);
        std::cout << hex << " " << neg << " " << nodes << " " << maxdepth << std::endl;
    }
}
