// Discard only graphs excluded by exact necessary conditions.
#include "../squared_intervals.hpp"
#include <iostream>
#include <string>

#ifdef NDEBUG
#error Enable assertions
#endif

int main(int argc, char** argv) {
    assert(argc == 2);
    int depth = std::stoi(argv[1]);
    assert(1 <= depth && depth <= 64);
    cosine::Test test;
    cosine::Mask graph[cosine::Max];
    int n, count=0;
    while (std::cin >> n) {
        assert(0 < n && n <= cosine::Max);
        for (int i=0; i<n; ++i) {
            if (!(std::cin >> graph[i])) return 2;
        }
        if (!test.refuted(n,graph,depth)) std::cout << count << '\n';
        ++count;
    }
    if (!std::cin.eof()) return 2;
    std::cout << "total " << count << '\n';
}
