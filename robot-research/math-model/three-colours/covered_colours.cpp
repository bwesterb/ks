// Read the graph list from low_degree_mates --list 18.
// Send only graphs without a proper three-colouring that survive the filter.
#include "../squared_intervals.hpp"
#include <bit>
#include <iostream>
#include <sstream>
#include <string>

using cosine::Mask;
using cosine::bit;

bool proper(const Mask* g, Mask todo, Mask a=0, Mask b=0, Mask c=0) {
    if(!todo) return true;
    int i=std::countr_zero(todo);
    todo^=bit(i);
    if(!(g[i]&a) && proper(g,todo,a|bit(i),b,c)) return true;
    if(!a) return false; // empty colours are interchangeable
    if(!(g[i]&b) && proper(g,todo,a,b|bit(i),c)) return true;
    if(!b) return false;
    return !(g[i]&c) && proper(g,todo,a,b,c|bit(i));
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int seen[19]{},fail[19]{},left[19]{};
    std::string line;
    while(std::getline(std::cin,line)) {
        std::istringstream input(line);
        Mask g[18],x;
        int n=0;
        while(input>>x){
            assert(n<18);
            g[n++]=x;
        }
        assert(n>=3);
        ++seen[n];
        if(proper(g,bit(n)-1)) continue;
        ++fail[n];
        cosine::Test test;
        if(!test.refuted(n,g,12)) {
            ++left[n];
            std::cout<<line<<"\n";
        }
    }
    assert(std::cin.eof());
    for(int n=3;n<=18;n++)
        std::cerr<<n<<" "<<seen[n]<<" "<<fail[n]<<" "<<left[n]<<"\n";
}
