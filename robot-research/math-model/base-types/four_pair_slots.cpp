// Four binary contexts through two horizontal labels. See 056by8.
// Optional arguments choose an inclusive lexicographic range of keys.
#include "../squared_intervals.hpp"
#include <iostream>
#include <map>
#include <string>
#include <bitset>
#include <set>
#include <ctime>
using namespace std;
static constexpr int STAR=3;
#include "four_pair_orders.hpp"
#include "four_pair_search.hpp"

int main(int argc,char** argv){
    assert(argc<=3);
    auto ans=orders();
    assert(ans.size()==14);
    for(auto& [key,v]:ans){
        if(argc>1&&key<argv[1])continue;
        if(argc>2&&key>argv[2])continue;
        Choices a;
        a.run(v);
        a.stat.print(key);
        assert(a.stat.left==0);
#ifdef TRACE
        cerr<<"done "<<key<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
#endif
    }
}
