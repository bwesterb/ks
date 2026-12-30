#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
U g[63];
int main(){
    long long total=0, graphs=0, triples=0, connected=0, odd=0, exact=0;
    int some=0, all=0, every=0;
    string s;
    while(cin>>s){
        int n=s[0]-63;assert(0<n&&n<=62);
        ++total;
        fill(g,g+n,0);
        for(int j=0,k=0;j<n;++j)for(int i=0;i<j;++i,++k){
            if(((s[1+k/6]-63)>>(5-k%6))&1){
                g[i]|=bit(j);g[j]|=bit(i);
            }
        }
        int mindeg=n;
        for(int i=0;i<n;++i)mindeg=min(mindeg,popcount(g[i]));
        if(mindeg<3)continue;
        ++graphs;
        bool good=false, always=true, goodall=false;
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(g[i]&bit(j))
        for(U z=g[i]&g[j]&(bit(j)-1);z;z&=z-1){
            int k=countr_zero(z); ++triples;
            U R=(bit(n)-1)&~(g[i]|g[j]|g[k]);
            assert(R);
            U left=R, side=0;
            bool bip=true;
            U todo=left&-left;left^=todo;
            while(todo){
                int x=countr_zero(todo);todo&=todo-1;
                U next=g[x]&left;
                if(!(side&bit(x)))side|=next;
                left^=next;
                todo|=next;
            }
            if(left){always=false;continue;}
            ++connected;
            for(U r=R;r;r&=r-1){
                int x=countr_zero(r);
                if((g[x]&R)&((side&bit(x))?side:~side))bip=false;
            }
            if(bip){always=false;continue;}
            ++odd;
            int ways=0;
            for(int v:{i,j,k}){
                bool ok=false;
                U C=(bit(n)-1)&~(g[v]|bit(v)|R);
                for(U q=C;q;q&=q-1)if(popcount(g[countr_zero(q)]&R)>=2)ok=true;
                ways+=ok;
            }
            if(ways){good=true;++exact;}
            else always=false;
            if(ways==3)goodall=true;
        }
        some+=good;all+=goodall;every+=always;
    }
    cout<<"input "<<total<<" min3 "<<graphs<<" some "<<some<<" all-poles "<<all<<" every-frame "<<every<<" frames "<<triples<<" conn "<<connected<<" odd "<<odd<<" some-exact "<<exact<<"\n";
}
