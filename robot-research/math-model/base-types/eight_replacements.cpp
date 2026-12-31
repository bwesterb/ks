// 056bp29. Each pair of compatible replacements gives eight bases.
constexpr int N=6;
#include "replacement_sources.hpp"

struct Eight : Engine{
    void join(const Alt& a,const Alt& b,int,int,int z,int u,int v)override{
        for(int i=0;i<6;i++){
            check8.sign[i][6]=i==a.x?u:a.m[i];
            check8.sign[i][7]=i==b.x?v:b.m[i];
        }
        check8.sign[6][7]=z;
        if(!check8.valid(8))return;
        for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)cout<<check8.sign[i][j]<<' ';
        cout<<'\n';
    }
};
int main(){
    Eight e;
    run(e);
    assert(check8.pass[2]==32);
}
