// 039g, same missed basis. Compile with assertions and read gap-charges.txt.
#ifdef NDEBUG
#error Run with assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using I = std::int64_t;
using Wide = __int128;
constexpr int B = 96, shift = 26, depth = 10;
constexpr I U = I(1)<<shift, trig_scale = I(1)<<60, unit = I(1)<<20;
constexpr I threshold = 47453133;  // Upper bound on U/sqrt(2).
static_assert(2*threshold*threshold > U*U);

I weight[B][B], cost[B][B], visits[depth+1], samples;
struct Trig { I c, s; };
std::vector<Trig> angles[depth+1];

// Integer floor of sqrt(n/d). The initial estimate has no role in the bound.
I root(Wide n, I d) {
    assert(n >= 0 && d > 0);
    I t = std::sqrt((long double)n/d);
    while (Wide(t)*t*d > n) --t;
    while (Wide(t+1)*(t+1)*d <= n) ++t;
    return t;
}

// Bounds scaled by trig_scale for cos(i*pi/(2n)), n a power of two.
std::pair<I,I> cosines(int i, int n) {
    constexpr I s = trig_scale;
    if (!i) return {s,s};
    if (i == n) return {0,0};
    if (i > n) {
        auto [a,b] = cosines(2*n-i,n);
        return {-b,-a};
    }
    auto [a,b] = cosines(2*i,n);
    return {root(Wide(s)*(s+a),2), std::min(s,root(Wide(s)*(s+b),2)+1)};
}

void prepare_angles(int k) {
    auto &v = angles[k];
    if (!v.empty()) return;
    int m = 512 << std::min(k,8);
    std::vector<I> table;
    for (int i=1; i<m; i+=2) {
        auto [l,h] = cosines(i,m);
        I val = l/(trig_scale/U);
        assert(h <= (val+2)*(trig_scale/U));
        table.push_back(val);
    }
    for (int i=0; i<m; ++i) {
        int j = i<m/2 ? i : m-1-i;
        v.push_back({i<m/2 ? table[j] : -table[j], table[m/2-1-j]});
    }
}

// One rectangle in (smallest absolute coordinate, 1-2*largest square).
// The midpoint is (u/D,w/D), half-width 1/D.
bool upper(I i, I j, int k) {
    prepare_angles(k);
    I m = angles[k].size(), D = 2*B*(1<<k), u = 2*i+1, w = 2*j+1;
    I t = D*D-u*u;
    I h = root(Wide(U)*U*t,D*D);
    I a = root(Wide(U)*U*(D-w)*D,2*t);
    I b = root(Wide(U)*U*(2*t-(D-w)*D),2*t);
    I au = a*u/D, bu = b*u/D;
    I miss = 13*U/(5*D) + 11*U/(7*m) + 14;
    I total = 0;
    for (auto [cs,sn] : angles[k]) {
        I x = std::abs(b*cs+au*sn)>>shift;
        I y = std::abs(a*cs-bu*sn)>>shift;
        I z = (h*sn)>>shift;
        I mx = std::max({x,y,z});
        if (mx >= threshold+miss) continue;
        I mn = std::min({x,y,z});
        I ilo = (std::max(I(0),mn-miss)*B)>>shift;
        I ihi = ((mn+miss)*B)>>shift;
        assert(mx > miss);
        I jlo = std::max(I(0),(U*U-2*(mx+miss)*(mx+miss))*B)>>(2*shift);
        I jhi = (U*U-2*(mx-miss)*(mx-miss))*B>>(2*shift);
        assert(ihi < B && jhi < B);
        I largest = 0;
        for (I p=ilo; p<=ihi; ++p)
            for (I q=jlo; q<=jhi; ++q)
                largest = std::max(largest,cost[p][q]);
        total += largest;
    }
    ++visits[k];
    samples += m;
    return total*1000 <= m*unit*154;
}

bool empty_interior(I i, I j, int k) {
    I d = B*(1<<k);
    return j*d >= (i+1)*(i+1) || 4*i*i >= (d+j+1)*d || 3*j >= d;
}

void box(I i, I j, int k) {
    if (empty_interior(i,j,k) || upper(i,j,k)) return;
    assert(k < depth);
    for (int a : {0,1}) for (int b : {0,1}) box(2*i+a,2*j+b,k+1);
}

int main() {
    std::string s;
    while (std::getline(std::cin,s)) {
        std::istringstream row(s);
        int i = -1, j = 0;
        row >> i;
        assert(0 <= i && i < B);
        I a;
        while (row >> a) {
            assert(j < B && 0 <= a && a <= 10000000000LL);
            weight[i][j++] = a;
        }
    }
    for (I i=0; i<B; ++i) for (I j=0; j<B; ++j) {
        if (empty_interior(i,j,0)) continue;
        I w = weight[i][j];
        assert(w > 0);
        for (int x=0; x<B; ++x) for (int y=0; y<B; ++y) {
            I a = weight[x][y];
            cost[x][y] = (2*unit*a+(a+w-1))/(a+w);
        }
        box(i,j,0);
    }
    for (auto a : visits) std::cout << a << " ";
    std::cout << samples << " angular intervals\n";
}
