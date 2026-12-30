// Four loose bases, 046d and 046e. Input from verify.py. No external libraries.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Set = uint32_t;
using Edges = uint64_t;
using Choices = __uint128_t;

struct Row {
    Set neighbours[3];    // Active rays perpendicular to each slot.
    Set hit[3] = {};      // Active choices forbidding each slot.
    Set one, two, three;  // Choices forbidding at least 1, 2, 3 slots.
    int id, key;
};

int A, K; // Numbers of active rays and active selections.
Set all, option[15], init[18], adj[30];
vector<Row> rows;
long long candidates, filtered, leaves;

void link_pair(int x, int y) {
    adj[x] |= Set(1) << y;
    adj[y] |= Set(1) << x;
}

void unlink_pair(int x, int y) {
    adj[x] ^= Set(1) << y;
    adj[y] ^= Set(1) << x;
}

// Only called on unassigned pairs. Reject if a length-three path exists.
bool legal(int x, int y) {
    for (Set s=adj[x]; s; s&=s-1)
        if (adj[__builtin_ctz(s)] & adj[y]) return false;
    return true;
}

Choices covers[54], available[8][8][8][8];
Edges prohibitions[81], same_pair[54];
int left_end[54], right_end[54], selected[6], ids[4];

void prepare() {
    // Choice i has the four base-3 digits of i as slot indices.
    Choices slots[4][8] = {};
    for (int i=0; i<81; ++i) {
        int pos[4], x=i;
        for (int a=0; a<4; ++a) {
            pos[a]=x%3;
            x/=3;
            for (int m=0; m<8; ++m)
                if (m >> pos[a] & 1) slots[a][m] |= Choices(1) << i;
        }
        int p=0;
        for (int a=0; a<4; ++a) for (int b=a+1; b<4; ++b) {
            int e=9*p+3*pos[a]+pos[b];
            prohibitions[i] |= Edges(1) << e;
            covers[e] |= Choices(1) << i;
            same_pair[e] = Edges(511) << (9*p);
            left_end[e] = A+3*a+pos[a];
            right_end[e] = A+3*b+pos[b];
            ++p;
        }
    }
    for (int a=0; a<8; ++a) for (int b=0; b<8; ++b)
        for (int c=0; c<8; ++c) for (int d=0; d<8; ++d)
            available[a][b][c][d]=slots[0][a]&slots[1][b]&slots[2][c]&slots[3][d];
}

int first(Choices s) {
    return Edges(s) ? __builtin_ctzll(Edges(s)) : 64+__builtin_ctzll(Edges(s >> 64));
}

void complete(Choices need, Edges possible, int depth) {
    if (!need) {
        ++leaves;
        for (int i : ids) cout << i << ' ';
        for (int i=0; i<depth; ++i) {
            int e=selected[i];
            cout << left_end[e]-A << ' ' << right_end[e]-A << ' ';
        }
        cout << '\n';
        return;
    }
    int size=__builtin_popcountll(Edges(need))+__builtin_popcountll(Edges(need >> 64));
    if (!possible || size > 9*(6-depth)) return;
    // Some legal edge must prohibit each remaining choice. Pick one
    // choice with few possible edges, then branch on its first such edge.
    Edges branch=0;
    int least=7;
    for (Choices s=need; s; s&=s-1) {
        Edges e=prohibitions[first(s)] & possible;
        int n=__builtin_popcountll(e);
        if (!n) return;
        if (n<least) {
            least=n;
            branch=e;
            if (n==1) break;
        }
    }
    for (; branch; branch&=branch-1) {
        int e=__builtin_ctzll(branch), x=left_end[e], y=right_end[e];
        possible &= ~(Edges(1) << e);
        if (!legal(x,y)) continue;
        selected[depth]=e;
        link_pair(x,y);
        complete(need & ~covers[e], possible & ~same_pair[e], depth+1);
        unlink_pair(x,y);
    }
}

void check(const Row& r, const Row& s, const Row& t, const Row& u) {
    ++candidates;
    const Row* four[] = {&r,&s,&t,&u};
    Set seen=0, twice=0, thrice=0, single=0, several=0, dead=0;
    for (auto v : four) {
        thrice |= twice & v->one;
        twice |= seen & v->one;
        seen |= v->one;
        several |= single & v->two;
        single |= v->two;
        dead |= v->three;
    }
    // A split of exactly 2+1 forces the same loose slots every time.
    Set split=single & ~dead & ~several & ~thrice;
    if (split) {
        for (auto v : four) for (Set h : v->hit)
            if ((h & split) && (h & split)!=split) return;
    }
    ++filtered;
    copy(init,init+A,adj);
    fill(adj+A,adj+A+12,0);
    int free_slot[4][15]={};
    for (int i=0; i<4; ++i) {
        ids[i]=four[i]->id;
        int x=A+3*i;
        link_pair(x,x+1);
        link_pair(x,x+2);
        link_pair(x+1,x+2);
        for (int j=0; j<3; ++j) {
            for (Set m=four[i]->neighbours[j]; m; m&=m-1)
                link_pair(x+j,__builtin_ctz(m));
            for (int k=0; k<K; ++k)
                if (!(four[i]->hit[j] >> k & 1)) free_slot[i][k] |= 1 << j;
        }
    }
    Choices need=0;
    for (int k=0; k<K; ++k)
        need |= available[free_slot[0][k]][free_slot[1][k]][free_slot[2][k]][free_slot[3][k]];
    Edges possible=0;
    for (int e=0; e<54; ++e)
        if (legal(left_end[e],right_end[e])) possible |= Edges(1) << e;
    complete(need,possible,0);
}

bool compatible(const Row& x, const Row& y) {
    for (Set a : x.neighbours) for (Set b : y.neighbours)
        if (__builtin_popcount(a & b)>1) return false;
    return true;
}

int main() {
    int n,keys;
    cin >> A >> K >> n >> keys;
    assert(A==17 || A==18);
    prepare();
    assert(1<=K && K<=15);
    all=(Set(1)<<K)-1;
    for (int i=0; i<K; ++i) cin >> option[i];
    for (int i=0; i<A; ++i) cin >> init[i];
    for (int i=0; i<n; ++i) {
        Row r;
        r.id=i;
        for (int j=0; j<3; ++j) {
            cin >> r.neighbours[j];
            for (int k=0; k<K; ++k)
                if (r.neighbours[j] & option[k]) r.hit[j] |= Set(1)<<k;
        }
        cin >> r.key;
        auto [a,b,c]=r.hit;
        r.one=a|b|c;
        r.two=(a&b)|(b&c)|(a&c);
        r.three=a&b&c;
        rows.push_back(r);
    }
    vector<vector<int>> cmp(keys,vector<int>(keys));
    for (auto& v : cmp) for (int& x : v) cin >> x;
    assert(cin);
    sort(rows.begin(),rows.end(),[](const Row& x,const Row& y){
        return __builtin_popcount(x.two)>__builtin_popcount(y.two);
    });
    vector<vector<char>> ok(n,vector<char>(n));
    vector<vector<int>> pair_list(all+1),full_list(all+1);
    for (int i=0; i<n; ++i) {
        for (int j=0; j<=i; ++j)
            ok[i][j]=cmp[rows[i].key][rows[j].key] && compatible(rows[i],rows[j]);
        for (Set m=rows[i].two;; m=(m-1)&rows[i].two) {
            pair_list[m].push_back(i);
            if (!m) break;
        }
        for (Set m=rows[i].three;; m=(m-1)&rows[i].three) {
            full_list[m].push_back(i);
            if (!m) break;
        }
    }
    for (int i=0; i<n; ++i) for (int j=0; j<=i; ++j) {
        if (!ok[i][j]) continue;
        auto& r=rows[i];
        auto& s=rows[j];
        Set any=r.one|s.one, pair=r.two|s.two;
        Set done=r.three|s.three|(r.two&s.one)|(s.two&r.one);
        for (int k=0; k<=j; ++k) {
            if (!ok[i][k] || !ok[j][k]) continue;
            auto& t=rows[k];
            // Need three forbidden slots altogether and two in one base.
            Set blank=all^(any|t.one), missing_pair=all^(pair|t.two);
            Set missing=all^(done|t.three|(any&t.two)|(pair&t.one));
            auto& list=blank ? full_list[blank] : pair_list[missing_pair];
            for (int l : list) {
                if (l>k) break;
                auto& u=rows[l];
                if ((missing&~u.one) || (missing_pair&~u.two)) continue;
                if (ok[k][l] && ok[j][l] && ok[i][l]) check(r,s,t,u);
            }
        }
    }
    cerr << "quadruples " << candidates << ", split test " << filtered
         << ", completion tests " << leaves << '\n';
}
