// 056bp32. Read one nine-base upper-triangular transition signature per line.
// Search for old-colour obstructions at an external pole. No colour
// or sign information from the preceding filters is used here.
#include "../squared_intervals.hpp"
#include <iostream>
#include <sstream>
#include <set>
#include <string>
#include <vector>
#include <numeric>
using namespace std;
using Mask=unsigned;
constexpr Mask bit(int i){return Mask(1)<<i;}
using Graph=array<Mask,28>;
long long total=0,square=0,valid_count=0,unmarked=0,tests=0,deep=0,pending=0;

struct Check{
    Graph g{};
    Mask bases[9]{};
    vector<Mask> palette;
    set<Mask> seen;
    void read(const string& row){
        istringstream input(row);
        int forms[9][9]{},id[27];
        iota(id,id+27,0);
        int contacts=0;
        for(int i=0;i<9;i++)for(int j=i+1;j<9;j++){
            int t;
            assert(input>>t);
            assert(0<=t&&t<624);
            forms[i][j]=t;
            contacts+=t<288;
            if(288<=t&&t<432){
                int a=id[3*i+(t-288)/48],b=id[3*j+(t-288)/16%3];
                for(int& k:id)if(k==b)k=a;
            }
        }
        assert(contacts==31);
        auto link=[&](int a,int b){
            int x=id[a],y=id[b];
            g[x]|=bit(y);g[y]|=bit(x);
        };
        for(int i=0;i<9;i++){
            for(int j=0;j<3;j++){
                link(3*i+j,3*i+(j+1)%3);
                bases[i]|=bit(id[3*i+j]);
            }
            for(int j=i+1;j<9;j++){
                int t=forms[i][j];
                if(t<288)link(3*i+t/96,3*j+t/32%3);
            }
        }
    }
    bool valid()const{
        for(int i=0;i<27;i++){
            if(g[i]&bit(i))return false;
            for(int j=0;j<i;j++)if(__builtin_popcount(g[i]&g[j])>1)return false;
        }
        return true;
    }
    // Select a slot in each basis, skipping those already met.
    void colour(int i,Mask c,Mask ban){
        if(i==9){palette.push_back(c);return;}
        if(c&bases[i])return colour(i+1,c,ban);
        for(Mask m=bases[i]&~ban;m;m&=m-1){
            int j=__builtin_ctz(m);
            colour(i+1,c|bit(j),ban|g[j]);
        }
    }
    // Branch on a mark meeting the first unblocked colour.
    // Two marks cannot have an old common perpendicular.
    void search(Mask marks,Mask neighbours,size_t start){
        if(!seen.insert(marks).second)return;
        while(start<palette.size()&&(marks&palette[start]))++start;
        if(start<palette.size()){
            for(Mask m=palette[start];m;m&=m-1){
                int i=__builtin_ctz(m);
                if(!(g[i]&neighbours))search(marks|bit(i),neighbours|g[i],start+1);
            }
            return;
        }
        Graph h=g;
        h[27]=marks;
        for(Mask m=marks;m;m&=m-1)h[__builtin_ctz(m)]|=bit(27);
        ++tests;
        static cosine::Test check;
        if(check.refuted(28,h.data()))return;
        ++deep;
        if(check.refuted(28,h.data(),34))return;
        ++pending;
        cout<<"left 28";
        for(auto m:h)cout<<' '<<m;
        cout<<'\n';
    }
};
int main(){
    string s;
    while(getline(cin,s)){
        Check x;x.read(s);++total;
        if(!x.valid()){++square;continue;}
        ++valid_count;
        x.colour(0,0,0);
        if(x.palette.empty())++unmarked;
        x.search(0,0,0);
    }
    cerr<<total<<' '<<square<<' '<<valid_count<<' '<<unmarked<<' '<<tests<<' '<<deep<<' '<<pending<<'\n';
    return pending?1:0;
}
