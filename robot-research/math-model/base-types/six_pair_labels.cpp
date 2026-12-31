#include "../squared_intervals.hpp"
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
using namespace std;
#include "two_star_order.hpp"
#include "five_pair_slots.hpp"


int main(){
    auto ans=orders();
    assert(ans.size()==123);
    for(const auto& [key,v]:ans){
        Choices<true> a;
        a.run(v);
        a.stat.print(key,true);
        assert(a.stat.left==0);
    }
}
