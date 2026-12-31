// Directed polar integration for 057p. Called by cubics_31.py.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>

using namespace std;
using I = __int128_t;
using L = long long;
constexpr int N = 8192;             // angle grid per quarter turn
constexpr int W = 2000;             // height grid
constexpr L K = 10000, S = K*K;     // coefficient grid and square root scale
constexpr L D = 100000000000000LL, UNIT = 10000000;
L up[N+1], lo[N+1];

int high(I x, I y) {
    if (x >= y) return 0;
    if (x <= 0) return N;
    L target = x*D/y;
    return min<int>(N, N+1-(upper_bound(up,up+N+1,target)-up));
}

int low(I x, I y) {
    if (x >= y) return 0;
    if (x <= 0) return N;
    L target = (x*D+y-1)/y;
    return max<int>(0, N-(lower_bound(lo,lo+N+1,target)-lo));
}

L root(L x) {
    L r = sqrt((long double)x);
    while (r*r > x) --r;
    while ((r+1)*(r+1) <= x) ++r;
    return r;
}

int shift(L c, L d, bool upward) {
    L a = c*c*(S-d*d);
    return upward ? high(a,a+d*d*S) : low(a,a+d*d*S);
}

bool small_cap(L c, L d) {
    L u = S+root(S*(S-c*c)), v = S+root(S*(S-d*d));
    u *= u;
    v *= v;
    return I(32)*S*(c*c*I(v)+d*d*I(u)) <= I(u)*v;
}

// Sum of lengths in periodic intervals of a fixed phase, variable width.
struct Phase {
    int diff[N+1]{};
    int value = 0;

    void endpoint(int x, int w, int sign) {
        int p = x+w/2+8*N;
        value += sign*((p/N)*w+min(w,p%N));
        int a = (p-w)%N, b = p%N;
        diff[a] -= sign;
        diff[b] += sign;
        if (a>b || w==N) diff[0] -= sign;
    }

    void interval(int l, int r, int w) {
        if (l < r) {
            endpoint(l,w,-1);
            endpoint(r,w,1);
        }
    }

    int best() const {
        int pos = value, peak = value, slope = 0;
        for (int i=0; i<N; ++i) {
            slope += diff[i];
            pos += slope;
            peak = max(peak,pos);
        }
        assert(pos == value);
        return peak;
    }
};

int cover(int x, int w) {
    return x <= 0 ? 0 : (x/N)*w+min(x%N,w);
}

int charge(L count) {
    return int((count*UNIT+4*N*W-1)/(4*N*W));
}

int width[W];

struct Polar {
    int j0, j1, polar[W+1];

    // Third-axis projection <= t/1000, first-winner projection in
    // [start/1000, stop/1000], with the first coefficient in [c,C]/K.
    Polar(L t, L c, L C, int start=0, int stop=1000) {
        j0 = max<int>(root(W*W/3),W*start/1000);
        j1 = W*stop/1000;
        auto north = [&](L x, L j) {
            L n = S*t*W/1000-root(S*(S-x*x))*j;
            I z = I(x)*x*S*(W*W-j*j);
            return n >= 0 ? low(I(n)*n,z) : 2*N-high(I(n)*n,z);
        };
        for (int j=j0; j<=j1; ++j) polar[j] = min(north(c,j),north(C,j));
    }

    struct Mass {L one,two,phase;};

    // If cutoff is nonzero use second projection >= cutoff/1000 and
    // sum the exact intersection lengths for one common first-frame phase.
    Mass area(L c, L d, L C, L E, L cutoff=0) const {
        L rlo = root((S-C*C)*(S-E*E));
        L rhi = root((S-c*c)*(S-d*d))+1;
        int eta0 = shift(C,d,false), eta1 = shift(c,E,true);
        L a = cutoff ? S*cutoff/1000 : root(S*S/3);
        Phase phases;
        L single = 0, duo = 0;
        for (L j=j0; j<j1; ++j) {
            L n = a*W-rhi*(j+1);
            L k = j+(n<=0);
            L r = (cutoff && n>=0) ? rlo : rhi;
            I z = I(S*S-r*r)*(W*W-k*k);
            int A = n>0 ? high(I(n)*n,z) : 2*N-low(I(n)*n,z);
            int B = min(polar[j],polar[j+1]);
            int l = max(B,eta0-A), u = min(4*N-B,eta1+A);
            int l2 = max(B-4*N,eta0-A), u2 = -B;
            int w0 = width[j];
            if (cutoff) {
                phases.interval(l,u,w0);
                phases.interval(l2,u2,w0);
            } else {
                auto V = [&](int w) {
                    return min({cover(u-l,w)+cover(u2-l2,w),
                                cover(2*A,w),cover(4*N-2*B,w)});
                };
                single += V(w0);
                duo += V(min(N,2*w0));
            }
        }
        return {single,duo,cutoff ? phases.best() : 0};
    }
};

constexpr int targets[4] = {665790,665790,860000,860000};
int tested[4], peak[4], total;

void trial(L c, L d, L h, int flag) {
    if (c>d || 9*(S-c*c)*(S-d*d)<=S*S) return;
    L C=c+h, E=d+h;
    if (small_cap(C,E)) flag &= 5;  // retain rows 0 and 2 only
    if (!flag) return;
    ++total;
    int retry = 0;
    auto record = [&](int i, int value) {
        ++tested[i];
        if (value >= targets[i]) retry |= 1<<i;
        else peak[i] = max(peak[i],value);
    };

    if (flag&3) {
        auto x = Polar(708,c,C).area(c,d,C,E);
        if (flag&1) record(0,charge(x.one)+136322);
        if (flag&2) record(1,charge(x.two));
    }
    if (flag&12) {
        auto x = Polar(750,c,C).area(c,d,C,E);
        int single = charge(x.one)+4*57246;
        int three = charge(x.two)+3*57246;
        if (single>=targets[2] || three>=targets[3]) {
            auto y = Polar(740,c,C).area(c,d,C,E);
            single = min(single,charge(y.one)+4*73496);
            three = min(three,charge(y.two)+3*73496);
        }
        if (flag&4) record(2,single);
        if (flag&8) {
            int v = charge(x.two)+4*57246;
            if (v>=targets[3]) {
                // With four tails the second winner must be private.
                auto y = Polar(755,c,C,0,660).area(c,d,C,E);
                auto z = Polar(755,d,E).area(d,c,E,C,660);
                int alt = charge(y.two+z.phase)+4*49743;
                v = max(min(v,alt),three);
            }
            record(3,v);
        }
    }
    if (retry) {
        assert(h>1);
        trial(c,d,h/2,retry);
        trial(c+h/2,d,h/2,retry);
        trial(c,d+h/2,h/2,retry);
        trial(c+h/2,d+h/2,h/2,retry);
    }
}

int main() {
#ifdef NDEBUG
    return 1;
#endif
    for (L &x:up) cin>>x;
    for (L &x:lo) cin>>x;
    assert(cin && is_sorted(up,up+N+1) && is_sorted(lo,lo+N+1));
    for (int j=root(W*W/3); j<W; ++j)
        width[j] = max(0,N-2*low((j+1)*(j+1),W*W-(j+1)*(j+1)));
    // Keep both axes on the same grid, clipping the first d-bin by
    // allowing its small overlap with the region covered by moments.
    for (int c=0; c<8200; c+=64)
        for (int d=max(2368,c); d<9500; d+=64) trial(c,d,64,15);
    cout<<"Polar rectangles "<<total<<'\n';
    for (int j=0; j<4; ++j) cout<<j<<" "<<tested[j]<<" "<<peak[j]<<'\n';
}
