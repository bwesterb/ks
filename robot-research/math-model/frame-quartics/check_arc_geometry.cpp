// Exact four- and six-dimensional interval checks in 101zb.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <utility>

#ifdef NDEBUG
#error Run with assertions enabled
#endif

namespace {
using I64 = std::int64_t;
using Wide = __int128;
constexpr I64 Q = I64(1) << 26;
constexpr I64 cap = 70*Q;
constexpr I64 target = 6445*Q/10000;
constexpr I64 light = (315*Q+999)/1000;

struct I {
    I64 a,b;
    constexpr I(I64 lo = 0, I64 hi = 0) : a(lo), b(hi) {
        constexpr I64 limit = I64(1'000'000'000)*Q;
        assert(-limit <= a && a <= limit && -limit <= b && b <= limit);
    }
};
constexpr I one{Q,Q}, two{2*Q,2*Q}, four{4*Q,4*Q};

I at(I64 v) { return {v,v}; }
I operator-(I x) { return {-x.b,-x.a}; }
I operator+(I x, I y) { return {x.a+y.a,x.b+y.b}; }
I operator-(I x, I y) { return x+(-y); }

I64 narrow(Wide n) {
    constexpr Wide limit = Wide(1'000'000'000)*Q;
    assert(-limit <= n && n <= limit);
    return I64(n);
}

I64 down(Wide n) { return narrow(n >= 0 ? n/Q : -((-n+Q-1)/Q)); }
I64 up(Wide n) { return -down(-n); }

I operator*(I x, I y) {
    auto [a,b] = std::minmax({Wide(x.a)*y.a,Wide(x.a)*y.b,Wide(x.b)*y.a,Wide(x.b)*y.b});
    return {down(a),up(b)};
}

I sq(I x) {
    x = {std::max({I64(0),x.a,-x.b}),std::max(x.b,-x.a)};
    return x*x;
}

I64 root(I64 v) {
    if (v <= 0) return 0;
    Wide n = Wide(v)*Q;
    I64 x = std::sqrt(double(n));
    assert(0 <= x && x <= 40000*Q);
    while (Wide(x)*x > n) --x;
    while (Wide(x+1)*(x+1) <= n) ++x;
    return x;
}

I sqrtI(I v) {
    assert(v.b >= 0);
    return {root(v.a),root(v.b)+1};
}

I divpos(I x, I y) {
    assert(x.a >= 0 && y.a > 0);
    return {narrow(Wide(Q)*x.a/y.b),narrow((Wide(Q)*x.b+y.a-1)/y.a)};
}

struct Axis { I a,b,c; };

// Bounds for the normalisation of (a,b,1) by monotonicity.
Axis unit(I a, I b) {
    I t = sqrtI(one+sq(a)+sq(b));
    auto norm = [](I x, I y) {
        return divpos(x,sqrtI(one+sq(x)+sq(y)));
    };
    return {{norm(at(a.a),at(b.b)).a,norm(at(a.b),at(b.a)).b},
            {norm(at(b.a),at(a.b)).a,norm(at(b.b),at(a.a)).b},
            divpos(one,t)};
}

// Upper bound on (sqrt(1+a^2)-1)/(2b), capped at 70.
I64 phi(I a, I b) {
    if (b.a == 0) return cap;
    I x = sqrtI(one+sq(at(a.b)))-one;
    return I64(std::min(Wide(cap),(Wide(Q)*x.b+2*b.a-1)/(2*b.a)));
}

I link(I a, I b, I u, I v) {
    return {std::min(b.a,v.a),std::min(std::max(b.b,v.b),std::max(phi(a,b),phi(u,v)))};
}

// At least one of two quadratics in z is nonpositive.
I outer(I y, I a, I b, I u, I v) {
    I z{cap,-1};
    for (auto [p,q] : {std::pair{a,b},std::pair{u,v}}) {
        I L = at(p.a)*at(y.a);
        I N = at(q.b);
        I disc = sq(N)-four*L*(one+L);
        if (disc.b < 0) continue;
        I R = N+sqrtI(disc);
        if (R.b == 0) continue;
        I64 lo = narrow(Wide(2*Q)*L.a/R.b);
        I64 hi = divpos(R,two*(one+L)).b;
        z = {std::min(z.a,lo),std::max(z.b,hi)};
    }
    return z;
}

bool D(I a, I b, I x, I y) {
    for (I i : {at(x.a),at(x.b)}) for (I j : {at(y.a),at(y.b)}) {
        I G = sq(a*i+b*j-i*j)-four*(b*i+one)*(a*j+one);
        if (G.b >= 0) return true;
    }
    return false;
}

bool H(I a, I b, I x, I z) {
    for (I i : {at(x.a),at(x.b)}) for (I j : {at(z.a),at(z.b)}) {
        I G = sq(a*(i-j))-four*(one+i*j)*(b*i+one)*(b*j+one);
        if (G.b >= 0) return true;
    }
    return false;
}

// Bits of cases are patterns 11,12,15,20,21 in that order.
int linked(std::array<I,4> box, int cases) {
    auto [a,b,u,v] = box;
    if (a.a > u.b) return 0;
    Axis A = unit(a,b), B = unit(u,v);
    I qe = A.a*B.a, qf = A.b*B.b, qn = A.c*B.c;
    if (qe.a > light || qf.a > light) return 0;
    if (qn.b+std::min(light,qe.b)+std::min(light,qf.b) < target) return 0;
    if ((sq(A.a-B.a)+sq(A.b-B.b)+sq(A.c-B.c)).a > 2*(Q-target)) return 0;
    I x = link(a,b,u,v), y = link(b,a,v,u);
    if (x.a > x.b || y.a > y.b) return 0;
    I z = outer(y,a,b,u,v), w = outer(x,b,a,v,u);
    if (z.a > z.b || w.a > w.b) return 0;
    if ((cases&1)  && !D(a,b,x,y) && !D(u,v,x,y)) cases ^= 1;
    if ((cases&2)  && !H(a,b,x,z) && !H(u,v,x,z)) cases ^= 2;
    if ((cases&4)  && !D(a,b,z,w) && !D(u,v,z,w)) cases ^= 4;
    if ((cases&8)  && !H(y,I(),x,z)) cases ^= 8;
    if ((cases&16) && !H(w,I(),x,z)) cases ^= 16;
    return cases;
}

struct Rot { I c,s; };

// Cosine and sine with q the tangent of half the angle in [0,pi/2].
Rot turn(I q) {
    auto sine = [](I t) { return divpos(two*t,one+sq(t)); };
    I c = divpos(one-sq(q),one+sq(q));
    I s{sine(at(q.a)).a,sine(at(q.b)).b};
    return {c,s};
}

// Pattern 13. The sign flag distinguishes w<0 from w>0.
bool hexagon(std::array<I,6> q, bool neg) {
    auto [r,t,C,D,X,Y] = q;
    if (neg && C.b < D.a) return false;
    if (!neg && r.b*1000 < 414*Q) return false;
    auto [ca,c] = turn(C);
    auto [cb,d] = turn(D);
    if ((ca*cb-c*d).b < target) return false;
    auto [a0,b0] = turn(r);
    auto [u0,v0] = turn(t);
    I a = a0*ca, b = b0*ca, u = u0*cb, v = v0*cb;
    I p = a*u+b*v-c*d;
    p.b = std::min(p.b,(ca*cb-c*d).b);
    p.a = std::max(p.a,target);
    if (p.a > p.b) return false;
    if ((sq(a-u)+sq(b-v)+sq(c+d)).a > 2*(Q-target)) return false;
    auto [x,y] = turn(X);
    auto [h,w] = turn(Y);
    if (neg) w = -w;
    I ac = x*b+y*c, bc = x*v-y*d;
    I av = h*a+w*c, bv = h*u-w*d;
    if (std::min({ac.b,bc.b,av.b,bv.b}) <= 0) return false;
    for (I* j : {&ac,&bc,&av,&bv}) {
        j->a = std::max(I64(0),j->a);
        j->b = std::min(Q,j->b);
        if (j->a > j->b) return false;
    }
    I l = ac*bc, m = av*bv;
    if (l.a > light || m.a > light) return false;
    l.b = std::min(l.b,light);
    m.b = std::min(m.b,light);
    if ((four*x*b*ac).a > sq(y*a).b && (four*x*v*bc).a > sq(y*u).b) return false;
    if ((four*h*a*av).a > sq(w*b).b && (four*h*u*bv).a > sq(w*v).b) return false;
    I j1 = y*b-x*c, j2 = w*u+h*d;
    I t1 = y*v+x*d, t2 = w*a-h*c;
    if (neg) {
        I f = a*w*j2+v*y*j1+x*h*j1*j2;
        I g = u*w*t2+b*y*t1+x*h*t1*t2;
        bool ab = f.a <= 0 && (l+m-w*y*ac*bv).b >= p.a;
        bool ba = g.a <= 0 && (l+m-w*y*av*bc).b >= p.a;
        return ab || ba;
    }
    return (a*w*t2+b*y*j1+x*h*j1*t2).a <= 0 && (sq(ac)+sq(av)-y*w*ac*av).b >= Q;
}

I64 nodes;
int maxdepth;

template<std::size_t N>
void visit(std::array<I,N> box, int cases, int depth) {
    ++nodes;
    maxdepth = std::max(maxdepth,depth);
    int i = depth%N;
    if constexpr (N == 4) {
        cases = linked(box,cases);
        if (!cases) return;
        I64 best = 0;
        for (int j = 0; j < 4; ++j) {
            I64 width = box[j].b-box[j].a;
            I64 cost = width*Q/(Q+box[j].a);
            if (width > 1 && cost > best) {
                i = j;
                best = cost;
            }
        }
    } else {
        static_assert(N == 6);
        if (!hexagon(box,cases)) return;
    }
    I64 low = box[i].a, high = box[i].b, mid = (low+high)/2;
    assert(low < mid && mid < high);
    box[i].b = mid;
    visit(box,cases,depth+1);
    box[i] = {mid,high};
    visit(box,cases,depth+1);
}

void stats() {
    std::cout << nodes << " " << maxdepth << std::endl;
    nodes = maxdepth = 0;
}
}

int main() {
    std::array<I,4> box;
    box.fill({0,cap});
    visit(box,31,0);
    stats();
    for (bool neg : {false,true}) {
        std::array<I,6> q;
        q.fill({0,Q});
        q[2] = q[3] = {0,Q/2};
        visit(q,neg,0);
        stats();
    }
}
