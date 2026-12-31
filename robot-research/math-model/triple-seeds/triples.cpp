// Generating triples, short cycles, and independent selections missing one base.
#define KS_COST_LIBRARY
#include "../one-generator/census.cpp"
#include <vector>
#include <set>
using namespace std;

struct Census : Graph {
    static constexpr int fail=99;
    vector<Mask> bases;
    vector<unsigned char> cache;
    int missing=0;
    int best=fail, worst=0, success=0;
    explicit Census(const string& s):Graph(s),cache(n*n*n) {
        Mask covered=0;
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(g[i]&bit(j)) {
            Mask z=g[i]&g[j]&(bit(j)-1);
            if(z){
                bases.push_back(bit(i)|bit(j)|z);
                covered|=bases.back();
            }
        }
        assert(covered==all);
    }

    int steps(Mask k) const {
        int d=0;
        while(k!=all){
            Mask hits=0,more=0;
            for(Mask r=k;r;r&=r-1){
                Mask a=g[low(r)];
                more|=hits&a;
                hits|=a;
            }
            more&=~k;
            if(!more)return fail;
            k|=more;
            ++d;
        }
        return d;
    }

    int minimum(Mask t) {
        int ans=fail;
        for(Mask i=t;i;i&=i-1)
            for(Mask j=i&(i-1)&~g[low(i)];j;j&=j-1)
                for(Mask k=j&(j-1)&~g[low(j)];k;k&=k-1) {
                    int a=low(i),b=low(j),c=low(k);
                    auto &d=cache[(n*a+b)*n+c];
                    if(!d)d=steps(bit(a)|bit(b)|bit(c));
                    if(d<ans)ans=d;
                }
        return ans;
    }

    void choices(Mask yes,Mask no,Mask omit) {
        Mask branch=0;
        for(Mask b:bases)if(b!=omit && !(b&yes)){
            Mask options=b&~no;
            if(!options)return;
            if(!branch||count(options)<count(branch))branch=options;
        }
        if(!branch){
            assert(omit); // the full family must be uncolourable
            int d=minimum(yes);
            ++missing;
            best=min(best,d);
            worst=max(worst,d);
            success+=(d!=fail);
            return;
        }
        for(Mask r=branch;r;r&=r-1)choices(yes|(r&-r),no|g[low(r)],omit);
    }

    // 0 pentagon, 1 hexagon, 2 pentagon and neighbour, 3 via a mate.
    // 4 no such cycle. Index a cycle at its least label.
    int kind=4;
    void inspect(Mask cycle,int length) {
        Mask s=close(0,0,cycle);
        if(s==all){kind=min(kind,length-5); return;}
        if(length==6||kind<=2)return;
        Mask near=0,twice=0;
        for(Mask r=cycle;r;r&=r-1){
            auto a=g[low(r)];
            twice|=near&a;
            near|=a;
        }
        for(Mask r=near&~s;r;r&=r-1)
            if(close(0,0,s|(r&-r))==all){kind=2;return;}
        if(kind==3)return;
        Mask second=0;
        for(Mask r=twice&~cycle;r;r&=r-1)second|=g[low(r)];
        for(Mask r=second&~s;r;r&=r-1)
            if(close(0,0,s|(r&-r))==all){kind=3;return;}
    }
    void path(int length,int left,int start,int last,Mask used) {
        if(kind<=length-5)return;
        Mask r=g[last]&~used&~(bit(start)-1);
        if(left==1)r&=g[start];
        for(;r;r&=r-1){
            Mask add=r&-r;
            if(left==1)inspect(used|add,length);
            else path(length,left-1,start,low(r),used|add);
        }
    }
    void cycles(){
        for(int k=5;k<=6;k++)
            for(int i=0;i<n;i++)path(k,k-1,i,i,bit(i));
    }
};

int main(int argc,char**argv){
    bool short_run=argc==2&&string(argv[1])=="--cycles";
    assert(argc==1||short_run);
    string row;
    long long total=0,kill=0;
    int seen=0,none=0,some=0,empty=0;
    map<int,int> types,depths,bests,worsts;
    while(getline(cin,row)){
        Census x(row);
        x.cycles();
        ++types[x.kind];
        ++seen;
        assert(x.mindeg>=3);
        if(short_run)continue;
        int d=x.minimum(x.all);
        ++depths[d];
        assert((x.kind==4)==(d==Census::fail));
        x.choices(0,0,0);
        for(Mask b:x.bases)x.choices(0,b,b);
        empty+=x.missing==0;
        none+=x.success==0;
        some+=x.success<x.missing;
        total+=x.missing; kill+=x.success;
        bests[x.best]++;worsts[x.worst]++;
        if(x.success==0)cout<<row<<'\n';
    }
    assert(cin.eof());
    cerr<<"graphs "<<seen<<" no rows "<<empty<<" no success "<<none
        <<" mixed or failing "<<some<<" rows "<<total<<" success "<<kill<<'\n';
    for(auto& d:{types,depths,bests,worsts}){
        for(auto [k,v]:d)cerr<<k<<"="<<v<<" ";
        cerr<<'\n';
    }
}
