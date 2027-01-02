// 109f. Find small ray sets on which each sampled cap misses a basis.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

using Rays = bitset<256>;
using Bases = bitset<128>;
using List = vector<int>;
constexpr int limit = 33;
int n, t;
vector<array<int, 3>> basis;
vector<Bases> clause;
vector<List> options;
long long visits, leaves;

int fresh(int i, const Rays& marked) {
    auto [x,y,z] = basis[i];
    return 3 - marked[x] - marked[y] - marked[z];
}

void search(Rays used, Bases banned, const List& open) {
    ++visits;
    if (open.empty()) {
        for (int i = 0; i < n; ++i)
            if (used[i]) cout << i << ' ';
        cout << '\n';
        ++leaves;
        return;
    }
    int budget = limit - int(used.count());
    if (budget <= 0) return;

    // Reserve disjoint groups of rays. A remaining solution has to
    // use at least k rays from this group, whichever option it takes.
    Rays reserved = used;
    int pivot = -1, fewest = t+1;
    for (int q : open) {
        int k = 3, total = 0;
        for (int i : options[q]) if (!banned[i]) {
            ++total;
            k = min(k, fresh(i, reserved));
        }
        if (total == 0) return;
        if (total < fewest) {
            pivot = q;
            fewest = total;
        }
        if (k == 0) continue;
        budget -= k;
        if (budget < 0) return;
        for (int i : options[q]) if (!banned[i]) {
            int left = k;
            // Each option had at least k fresh rays before this group.
            // If fewer remain during reservation, take all of them.
            for (int x : basis[i]) if (!reserved[x]) {
                reserved.set(x);
                if (--left == 0) break;
            }
        }
    }

    List rest;
    for (int i : options[pivot]) if (!banned[i]) {
        Rays more = used;
        for (int x : basis[i]) more.set(x);
        if (more.count() <= limit) {
            Bases present;
            for (int j = 0; j < t; ++j)
                if (fresh(j, more) == 0) present.set(j);
            if ((banned & present).none()) {
                rest.clear();
                for (int q : open)
                    if ((clause[q] & present).none()) rest.push_back(q);
                search(more, banned, rest);
            }
        }
        banned.set(i);
    }
}

int main() {
    int m;
    cin >> n >> t >> m;
    assert(n == 205 && t == 110 && m == 1572);
    basis.resize(t);
    vector<int> degree(n);
    for (auto& b : basis)
        for (int& x : b) {
            cin >> x;
            assert(0 <= x && x < n);
            ++degree[x];
        }
    for (auto& b : basis)
        stable_sort(b.begin(), b.end(), [&](int x, int y) {
            return degree[x] < degree[y];
        });
    List open;
    clause.resize(m);
    options.resize(m);
    for (int q = 0; q < m; ++q) {
        int len;
        cin >> len;
        options[q].resize(len);
        for (int& i : options[q]) {
            cin >> i;
            assert(0 <= i && i < t);
            clause[q].set(i);
        }
        open.push_back(q);
    }
    assert(cin);
    search({}, {}, open);
    cerr << "nodes " << visits << " leaves " << leaves << '\n';
}
