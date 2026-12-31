// Directed four-angle check for 057v. Feed it the output of turn_samples.py.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;
using Z = int64_t;
constexpr int N = 1024;
constexpr Z Q = Z(1) << 27;
constexpr Z cap = Q*29760/1000000;

Z ml(Z a, Z b) { return a*b/Q; }
Z mh(Z a, Z b) { return (a*b+Q-1)/Q; }
Z dl(Z a, Z b) { return a*Q/b; }
Z dh(Z a, Z b) { return (a*Q+b-1)/b; }
Z sl(Z a) { return ml(a,a); }
Z sh(Z a) { return mh(a,a); }
Z fourth(Z a) { return sh(sh(min(Q,a))); }
Z pos(Z a) { return max(Z(0),a); }

struct Sample {
    Z s0, s1, c0, c1, t0, t1, x0, x1, L, D;
} p[2*N+1];
Z h0;

// 044, equations (4)-(5). The two intervals start at indices i,j.
Z triangle(int i, int j) {
    Z delta = p[i].t0-p[j+1].t1;
    if (delta <= 0 || p[j].s0 == 0) return 0;
    Z h = dl(ml(delta,ml(p[i].s0,p[j].s0)),
             p[j].s1+mh(p[i].s1,p[j].c1));
    Z den = p[j+1].s1-ml(p[i+1].c0,p[j+1].c0);
    if (den > 0) {
        Z b = pos(Q-p[i+1].s1)+ml(p[j].t0,p[i+1].c0);
        h = min(h,dl(ml(b,p[j+1].s0),den));
    }
    if (h == 0) return 0;
    Z a = p[i+1].t1, b = p[j+1].t1;
    Z w = mh(p[i+1].s1,p[j].c1);
    Z z = min(a,b+mh(a-b,dh(w,w+p[j].s0)));
    Z m = 2*Q+1+(sh(h)-4*h+sh(a)+sh(b)+sh(z)+mh(a,b)+mh(a,z)+mh(b,z))/6;
    // sqrt(m) <= (m+9/4)/3, pi < 355/113.
    Z scale = (1420*mh(m,m+9*Q/4)+338)/339;
    return dl(ml(delta,h),scale);
}

Z local(int a, int c) {
    Z x = p[a].x1, y = p[c].x1, v = p[c+1].x0;
    Z ans = p[a+1].L;
    ans += 1+74*(h0-p[a+1].D-p[2*N-a].D)/2000;
    ans += 1+(-77*Q+105*(x+y)+35*mh(x,y))/160000;
    ans += 1+(90*(x-v)+205*(sh(x)-sl(v)))/100000;
    for (int i : {a,2*N-1-a}) for (int j : {c,2*N-1-c})
        ans -= triangle(i,j);
    return ans;
}

struct Angle {
    Z l, h, cl, ch, x;
    Angle(int i, int w) :
        l(p[2*i].t0), h(p[2*(i+w)].t1),
        cl(p[i+w].c0), ch(p[i].c1), x(p[i].x1) {}
};

// Lower bound on (D-J) times the fraction assigned to the first entry.
Z price(Z l, Z h, int c, int d, int w) {
    Angle t(c,w), u(d,w);
    if (h >= ml(t.l,u.l) || 11*h >= 5*Q) return 0;
    Z first = 5*Q-11*h;
    Z shell = fourth(h)+mh(sh(pos(Q-sl(l))),Q+(t.x+u.x+1)/2);
    Z pl = ml(t.cl,u.cl), ph = mh(t.ch,u.ch);
    Z tl = ml(t.l,u.l), th = mh(t.h,u.h);
    auto lower = [&](Z a, Z b, Z v1, Z v2, Z v3, Z v4) {
        Z sum = shell;
        for (Z v : {v1,v2,v3,v4}) sum += fourth(mh(v,ph));
        Z den = first+pos(5*Q-11*ml(a,pl))+pos(5*Q-11*ml(b,pl));
        return (35*pos(3*Q-sum)/8)*first/den;
    };
    Z plus = lower(tl-h,pos(Q-mh(h,th)),th-l,pos(Q-ml(l,tl)),
                   u.h+mh(h,t.h),t.h+mh(h,u.h));
    Z minus = lower(pos(u.l-mh(h,t.h)),pos(t.l-mh(h,u.h)),
                    th+h,Q+mh(h,th),pos(u.h-ml(l,t.l)),pos(t.h-ml(l,u.l)));
    return min(plus,minus);
}

vector<Z> tab[2*N];
Z nodes = 0;
int width = N;
void check(int a, int b, int c, int d, int w) {
    if (a>b || (a==b && c>d)) return;
    ++nodes;
    width = min(width,w);
    int m = N/w;
    auto peak = [&](int i, int j) { return tab[w][(i/w)*m+j/w]; };
    Z need = 2500*(peak(a,c)+peak(b,d)-cap);
    if (need <= 0) return;
    int k = b-a;
    if (need <= price(p[a+b+2*w].c0,p[a+b].c1,c,d,w)
        && need <= price(p[max(0,k-w)].s0,p[k+w].s1,c,d,w)) return;
    if (w == 1) {
        cerr << "unresolved " << a << ' ' << b << ' ' << c << ' ' << d
             << " need " << need << '\n';
        exit(1);
    }
    int z = w/2;
    for (int i=0;i<16;++i)
        check(a+z*(i&1),b+z*((i>>1)&1),c+z*((i>>2)&1),d+z*(i>>3),z);
}

int main() {
    Z n,q;
    cin >> n >> q >> h0;
    if (!cin || n != N || q != Q) return 1;
    for (auto &x : p) {
        cin >> x.s0 >> x.s1 >> x.c0 >> x.c1 >> x.t0 >> x.t1
            >> x.x0 >> x.x1 >> x.L >> x.D;
        if (!cin) return 1;
    }
    for (int a=0;a<N;++a) for (int c=0;c<N;++c)
        tab[1].push_back(local(a,c));
    for (int w=2;w<=N;w*=2) {
        int n = 2*N/w;
        auto &v = tab[w/2];
        for (int i=0;i<n;i+=2) for (int j=0;j<n;j+=2) {
            int k = i*n+j;
            tab[w].push_back(max({v[k],v[k+1],v[k+n],v[k+n+1]}));
        }
    }
    check(0,0,0,0,N);
    cout << "boxes " << nodes << " smallest width " << width << '/' << N << '\n';
}
