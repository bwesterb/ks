// Omitting one or two poles in extensions of the golden thirteen.
// See 106d. Use C++20 with assertions and signed-overflow checking.
#include "projection.hpp"

M forbidden;

void solve(const Set& K){
    int k=K.size(), m=(cap-k)/2;
    if(k<=12&&!visited.insert(K).second)return;
    ++nodes[k];
    Graph H(K);
    Options result;
    M cover=0;
    int count=0;
    bool chosen=false;
    // A single extension suffices except at m=7 with one
    // forbidden pole. Cover every other pole in that case.
    for(M c:colours){
        if(c&forbidden)continue;
        M s=0;
        auto found=[&](M z){s=z;return true;};
        if(!H.extend(c,found))continue;
        if(k==cap)return;
        if(m<=6){
            Options opts=Paths(H,K,s).options();
            if(opts.empty())return;
            if(!chosen||opts.size()<result.size())result=move(opts);
            chosen=true;
            if(result.size()<=1||++count>=3)break;
        }else if(c&~cover){
            Options opts=Paths(H,K,s).options();
            result.insert(result.end(),opts.begin(),opts.end());
            cover|=c;
            ++count;
            if(cover==(poles^forbidden))break;
        }
    }
    if(m>6){
        assert(m==7&&k==0&&has_single_bit(forbidden));
        if(cover!=(poles^forbidden)){
            cerr<<"cover fail "<<cover<<" at "<<m<<" with "<<count<<" colours\n";
            for(int i:K)cerr<<i<<" ";
            cerr<<"\n";
            assert(false);
        }
        sort(result.begin(),result.end());
        result.erase(unique(result.begin(),result.end()),result.end());
    }else if(!chosen){
        cerr<<"No colouring at k="<<k<<" omitting "<<forbidden<<"\n";
        assert(false);
    }
    adds[k]+=result.size();
    for(auto &extra:result){
        assert(!extra.empty());
        if(earlier(K,extra))continue;
        solve(mergeSets(K,extra));
    }
}

void initial(Set k,int a){
    ++seeds[k.size()];
    solve(k);
    if(k.size()+1>cap)return;
    for(int j=a;j<(int)groups.size();++j){
        Set u=mergeSets(k,groups[j]);
        if(u.size()<=cap&&u!=k)initial(move(u),j+1);
    }
}

int main(int argc,char** argv){
    assert(argc==2);
    string test=argv[1];
    assert(test=="one"||test=="two");
    cap=test=="one"?14:12;
    depth=6;
    setup();
    rotate(groups.begin(),groups.begin()+32,groups.begin()+36);
    for(int i=0;i<13;++i)for(int j=0;j<(test=="one"?1:i);++j){
        visited.clear();
        forbidden=test=="one"?bit(i):bit(i)|bit(j);
        initial({},0);
        cerr<<forbidden<<" passed\n";
    }
    report();
    cout<<"known seeds nodes options\n";
    for(int i=0;i<=cap;++i)cout<<i<<" "<<seeds[i]<<" "<<nodes[i]<<" "<<adds[i]<<"\n";
}
