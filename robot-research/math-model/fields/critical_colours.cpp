// Read graph6 from geng -qfd3. Proper search as in 073.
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

int main(){
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string s;
    long long seen[20]{},fail[20]{},critical[20]{},partial[20]{},live[20]{};
    while(std::cin>>s){
        int n=(int)s[0]-63;
        assert(4<=n&&n<=18);
        assert((int)s.size()==1+(n*(n-1)/2+5)/6);
        Mask g[18]{};
        int r=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i,++r)
           if(((int)s[1+r/6]-63)&(1<<(5-r%6))){
              g[i]|=bit(j);g[j]|=bit(i);
           }
        ++seen[n];
        auto all=bit(n)-1;
        if(proper(g,all))continue;
        ++fail[n];
        bool ok=true;
        for(int i=0;i<n;++i)if(!proper(g,all^bit(i))){ok=false;break;}
        if(!ok)continue;
        ++critical[n];
        cosine::Test test;
        if(test.refuted(n,g,12))continue;
        ++partial[n];
        if(test.refuted(n,g,40))continue;
        ++live[n];
        std::cout<<n;
        for(int i=0;i<n;++i)std::cout<<" "<<g[i];
        std::cout<<"\n";
    }
    for(int n=4;n<=18;++n)if(seen[n])
       std::cerr<<n<<" "<<seen[n]<<" "<<fail[n]<<" "<<critical[n]<<" "<<partial[n]<<" "<<live[n]<<std::endl;
}
