// Two binary contexts through each of two labels. See 056by9.
// Optional arguments choose an inclusive lexicographic range of keys.
#include "../squared_intervals.hpp"
#include <iostream>
#include <map>
#include <string>
#include <bitset>
#include <set>
#include <ctime>
using namespace std;
static constexpr int STAR=2;
#include "four_pair_orders.hpp"
#include "four_pair_search.hpp"

int main(int argc,char** argv){
    assert(argc<=3);
    auto ans=orders();
    assert(ans.size()==38);
    for(auto& [key,v]:ans){
        if(argc>1&&key<argv[1])continue;
        if(argc>2&&key>argv[2])continue;
        // Interchange labels with or without simultaneous reversal.
        string q,u;
        for(int t : {0,2,1,3})q.push_back(char('4'-(key[t]-'0')));
        for(int t : {3,1,2,0})u.push_back(key[t]);
        if(min(q,u)<key)continue;
        Choices a;
        a.run(v);
        a.stat.print(key);
        assert(a.stat.left==a.rescued);
#ifdef TRACE
        cerr<<"done "<<key<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
#endif
    }
}
