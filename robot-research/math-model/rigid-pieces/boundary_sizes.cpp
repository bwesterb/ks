// Read the output of low_degree_mates --list 15.
// Enumerate every marked subset, including all vertices of degree two.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <bit>
using namespace std;

using Mask = unsigned;
struct Side {
    int m=0;
    array<Mask,15> g{};
    vector<Mask> bases, colourings;
    Mask compulsory=0;
    void visit(Mask ones,Mask unavailable) {
        for(Mask t:bases) if(!(t&ones)) {
            for(Mask r=t&~unavailable; r; r&=r-1) {
                unsigned i=countr_zero(r);
                visit(ones|(1u<<i),unavailable|g[i]);
            }
            return;
        }
        colourings.push_back(ones);
    }
    explicit Side(const string& line) {
        istringstream input(line);
        Mask x;
        while(input>>x) g.at(m++)=x;
        Mask covered=0;
        for(int i=0;i<m;i++) {
            if(popcount(g[i])==2) compulsory|=1u<<i;
            for(int j=0;j<i;j++) if(g[i]&(1u<<j)) {
                Mask k=g[i]&g[j]&((1u<<j)-1);
                if(k) {
                    bases.push_back(k|(1u<<i)|(1u<<j));
                    covered|=bases.back();
                }
            }
        }
        assert(covered==(1u<<m)-1);
        visit(0,0);
        assert(!colourings.empty());
    }
    int examine(int (&bound)[2][3]) const {
        Mask room=((1u<<m)-1)^compulsory;
        int tried=0;
        for(Mask s=room;;s=(s-1)&room) {
            ++tried;
            Mask marked=compulsory|s;
            int d=popcount(marked);
            int k=3;
            for(Mask c:colourings) {
                k=min(k,popcount(c&marked));
                if(k==0) break;
            }
            bool free=true;
            for(Mask b:bases) if((b&marked)==b) free=false;
            for(int j=0;j<k;j++){
                bound[0][j]=min(bound[0][j],d);
                if(free) bound[1][j]=min(bound[1][j],d);
            }
            if(!s)return tried;
        }
    }
};
int main(){
    int bound[16][2][3];
    for(auto& m:bound)for(auto& t:m)for(int& x:t)x=99;
    long long total[16]{},tested[16]{};
    string line;
    while(getline(cin,line)){
        Side s(line);
        total[s.m]++;
        tested[s.m]+=s.examine(bound[s.m]);
    }
    for(int m=3;m<=15;++m) {
        cout<<m<<" "<<total[m]<<" "<<tested[m];
        for(auto& t:bound[m])for(int x:t)cout<<" "<<x;
        cout<<"\n";
    }
}
