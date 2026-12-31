// 056by10. In the 2+2 case with three cross contacts, count
// rows surviving the signed projection tests with four hits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
static constexpr int STAR=2;
#include "four_pair_orders.hpp"

int main(){
    auto keys=orders();
    assert(keys.size()==38);
    for(const auto& [key,v]:keys){
        Stars s;
        s.initialise(v);
        if(s.c<3)continue;
        assert(s.c==3);
        s.generate();
        int n=0;
        for(const auto& r:s.rows)if(r.cost==4)++n;
        cout<<key<<' '<<s.rows.size()<<' '<<n<<'\n';
        assert(!n);
    }
}
