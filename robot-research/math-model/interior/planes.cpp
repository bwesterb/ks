// The interval part of 047b. Each input graph may use the same
// geometric ray for several nonadjacent vertices.
#define KS_WIDE_INTERVALS
#include "../squared_intervals.hpp"
#include <iostream>

int main(){
    cosine::Test test;
    int n;
    long long row = 0;
    while(std::cin >> n){
        cosine::Mask g[cosine::Max];
        assert(0 < n && n <= cosine::Max);
        for(int i=0;i<n;++i)std::cin >> g[i];
        assert(std::cin);
        if(!test.refuted(n,g,1))std::cout << row << '\n';
        ++row;
    }
    assert(std::cin.eof() && std::cout.good());
    std::cerr << "Tested " << row << " plane graphs\n";
}
