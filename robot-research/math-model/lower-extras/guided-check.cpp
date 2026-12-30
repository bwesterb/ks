// Reuse Node and rec_check from 029 with its command-line driver disabled.
// Renaming main loses the language's implicit return from that unused function.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_029_driver
#include "check.cpp"
#undef main
#pragma GCC diagnostic pop
#include "guidance.hpp"
#include <random>

struct Statistics {
    int nodes = 0, skip = 0, cuts = 0, rejects = 0, with_witness = 0, prefer = 0;
    void print(const char* label) const {
        std::cout << label << ' ' << nodes << ' ' << skip << ' ' << cuts << ' '
                  << rejects << ' ' << with_witness << ' ' << prefer << '\n';
    }
};

void same_rows(const Cover& a, const Cover& b) {
    assert(a.variables == b.variables && a.rows == b.rows);
    for (int i = 0; i < a.rows; ++i)
        assert(a.original[i] == b.original[i] && a.clause[i] == b.clause[i]);
    for (int j = 0; j < a.variables; ++j) assert(a.hits[j] == b.hits[j]);
}

// Use 029's full transversal enumeration. The archive lacks solver clause
// IDs, so ties follow that enumeration. Match the live truncation limits.
void collect_rows(const Node& v, Cover& p) {
    int location[512], raw = 0;
    std::fill(location,location+v.vars,-1);
    begin_rows(p);
    Cover ordinary{};
    for (int width = 2; width <= 7 && raw < 128; ++width) {
        int count = 0;
        for (auto& row : v.clauses[width]) {
            if (++count > 80 || raw == 128) break;
            Mask c = 0;
            for (int h = 0; h < width; ++h) {
                int i = row[h];
                if (location[i] < 0) {
                    if (p.variables == 64) return;
                    location[i] = p.add_variable(v.left[i],v.right[i]);
                    ordinary.add_variable(v.left[i],v.right[i]);
                }
                c |= bit(location[i]);
            }
            add_row(p,raw,c);
            ordinary.add_clause(raw,c);
            same_rows(p,ordinary);
            ++raw;
            if (p.rows == 64) return;
        }
    }
}

Advice verify(Cover& p, Statistics& stats, int limit) {
    ++stats.nodes;
    if (p.rows < 3) {
        ++stats.skip;
        return {Action::Skip,-1};
    }
    auto a = guide(p,limit);
    switch (a.action) {
    case Action::Skip:
        ++stats.skip;
        break;
    case Action::Cut:
        ++stats.cuts;
        assert(!p.interrupted);
        assert(!rec_check(p,p.reasons,0));
        break;
    case Action::Reject:
        ++stats.rejects;
        assert(a.variable >= 0 && a.variable < p.variables);
        assert(!rec_check(p,p.reasons & ~p.hits[a.variable],bit(a.variable)));
        if (!p.interrupted) {
            assert(rec_check(p,all(p.rows),0));
            ++stats.with_witness;
        }
        break;
    case Action::Prefer:
        ++stats.prefer;
        assert(a.variable >= 0 && a.variable < p.variables && p.hits[a.variable]);
        break;
    }
    return a;
}

// Small random cases additionally use direct enumeration of all subsets.
// Very low limits exercise the path where a first alternative is eliminated
// but a later search times out.
void random_tests() {
    Statistics stats;
    std::mt19937 rng(29);
    for (int t = 0; t < 20000; ++t) {
        Cover p{}, ref{};
        begin_rows(p);
        int n = 4 + rng()%8, m = 5 + rng()%18;
        for (int i = 0; i < n; ++i) {
            p.add_variable(i,31);
            ref.add_variable(i,31);
            for (int j = 0; j < i; ++j) if (rng()%5 < 2) {
                p.bad[i] |= bit(j);
                p.bad[j] |= bit(i);
            }
        }
        std::vector<Mask> rows;
        for (int i = 0; i < m; ++i) {
            int w = std::min(n,2 + int(rng()%5));
            Mask r = 0;
            while (count(r) < w) r |= bit(rng()%n);
            rows.push_back(r);
        }
        std::stable_sort(rows.begin(),rows.end(),[](Mask x, Mask y) { return count(x) < count(y); });
        for (int i = 0; i < m; ++i) {
            add_row(p,i,rows[i]);
            ref.add_clause(i,rows[i]);
            same_rows(p,ref);
        }
        auto a = verify(p,stats,t%9+1);
        if (a.action == Action::Cut || a.action == Action::Reject) {
            Mask forced = a.action == Action::Reject ? bit(a.variable) : 0;
            for (Mask s = forced; s < bit(n); ++s) {
                if ((s & forced) != forced) continue;
                bool allowed = true;
                for (Mask z = s; z; z &= z-1)
                    if (s & p.bad[first(z)]) { allowed = false; break; }
                if (!allowed) continue;
                bool all_hit = true;
                for (Mask z = p.reasons; z; z &= z-1)
                    if (!(s & p.clause[first(z)])) { all_hit = false; break; }
                assert(!all_hit);
            }
        }
    }
    assert(stats.rejects > stats.with_witness && stats.with_witness > 0 && stats.cuts > 0);
    stats.print("random");
}

void example(const Node& v, const Cover& p, Advice a) {
    auto check = [&](std::initializer_list<int> values, int x, int y, int u, int w) {
        Mask yes = 0;
        for (int i : values) yes |= bit(i);
        for (int i = 0; i < v.T; ++i) assert(count(v.base[i] & yes) == 1);
        int twice = 0;
        for (int i : values) {
            assert(!(v.G[i] & yes));
            twice += count(v.open[i] & yes);
        }
        assert(twice == 4 && (v.open[x] & bit(y)) && (v.open[u] & bit(w)));
        assert((yes & bit(x)) && (yes & bit(y)) && (yes & bit(u)) && (yes & bit(w)));
    };
    check({0,5,8,12,14,15,18,22,25,26},8,14,18,26);
    check({0,6,7,9,12,13,18,22,25,27},13,18,18,27);
    assert(v.G[13] & v.G[26] & bit(11));
    assert(v.G[26] & bit(27));
    assert(a.action == Action::Reject && !p.interrupted);
    assert(p.left[a.variable] == 18 && p.right[a.variable] == 26);
}

int main() {
    std::cout << "group nodes skip cut reject reject_with_cover prefer\n";
    random_tests();
    Statistics group[2];
    bool fixture = false;
    int T = 0, seed = 0, probe = 0, shape = 0, row = 0;
    std::string line;
    while (std::getline(std::cin,line)) {
        if (line.empty()) continue;
        std::istringstream input(line);
        if (line[0] == '#') {
            char hash;
            input >> hash >> T >> seed >> probe >> shape;
            assert(input && (T == 12 || T == 13));
            row = 0;
            continue;
        }
        ++row;
        int d, level;
        std::string g, h;
        input >> d >> level >> g >> h;
        assert(input);
        Node v(g,h,false);
        assert(v.T == T && d == v.E);
        Cover p{};
        collect_rows(v,p);
        p.incompatible(v.G,v.n);
        v.verify(p);
        auto a = verify(p,group[T-12],80);
        if (T == 12 && seed == 1 && probe == 1 && shape == 9 && row == 26) {
            example(v,p,a);
            fixture = true;
        }
    }
    assert(fixture && group[0].nodes + group[1].nodes == 7506);
    group[0].print("T12");
    group[1].print("T13");
}
