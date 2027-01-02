// Check each emitted graph6 record, including nonminimal graphs.
#include <iostream>
#include <string>
#include <cassert>
#include "squared_intervals.hpp"

cosine::Test tester;
int main(int argc, char** argv) {
    std::string s, tag;
    int count = 0, left = 0;
    assert(argc == 2);
    while (std::cin >> tag >> s) {
        assert(tag == "CAND");
        int n = s[0]-63, k = 0;
        assert(0 < n && n < 32 && s.size() == 1+(n*(n-1)/2+5)/6);
        cosine::Mask g[32] = {};
        for (int u=0; u<n; ++u) for (int v=0; v<u; ++v, ++k) {
            if (((s[1+k/6]-63) >> (5-k%6)) & 1) {
                g[u] |= 1u << v;
                g[v] |= 1u << u;
            }
        }
        ++count;
        if (!tester.refuted(n, g, std::stoi(argv[1]))) {
            std::cout << "CAND " << s << '\n';
            ++left;
        }
    }
    assert(std::cin.eof());
    std::cerr << count << " " << left << std::endl;
}
