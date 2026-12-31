#include "separated_intervals.hpp"
#include <cstdio>
#include <cstdlib>

int main(){
    static cosine::Test test;
    int seen=0,left=0;
    for(;;){
        cosine::Mask g[cosine::Max]{};
        if(scanf("%u",&g[0])!=1)break;
        for(int i=1;i<25;i++)if(scanf("%u",&g[i])!=1)abort();
        ++seen;
        cosine::eq.clear();
        int anchor[3]={};
        for(int r=0;r<4;++r){
            int a[3]={};
            for(int i=3*r;i<3*r+3;++i)
                for(int j=0;j<3;++j)if(g[i]&(3u<<(12+2*j))){
                    if(a[j])abort();
                    a[j]=cosine::number(22,i);
                }
            if(a[0]&&a[1]&&a[2]){
                for(int j=0;j<3;++j){
                    if(!anchor[j])anchor[j]=a[j];
                    else cosine::eq.push_back({anchor[j],a[j]});
                }
            }
        }
        if(!test.refuted(25,g,1))++left;
    }
    printf("tests %d unresolved %d\n",seen,left);
}
