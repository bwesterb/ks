// Exact completion test for 106b. Use C++20 with assertions and
// signed-overflow checking. The default budget is 18 and depth 4.
#include "projection.hpp"

void solve(const Set& K){
    int k=K.size(), m=(cap-k)/2;
    if(k<=12&&!visited.insert(K).second)return;
    ++nodes[k];
    Graph H(K);
    Options result;
    M cover=0;
    int count=0;
    bool chosen=false;
    // For m <= 4 a single colouring suffices. For m > 4 collect
    // colourings covering P, then use the averaging test below.
    for(M c:colours){
        M s=0;
        auto found=[&](M z){s=z;return true;};
        if(!H.extend(c,found))continue;
        if(k==cap)return;
        if(m<=4){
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
            if(cover==poles)break;
        }
    }
    if(m>4){
        // Some choice hits at least ceil(m/count) of the m poles,
        // counting repetitions and padding a shorter list.
        if(cover!=poles||count*(m-5)>=m){
            cerr<<"cover fail "<<cover<<" at "<<m<<" with "<<count<<" colours\n";
            for(int i:K)cerr<<i<<" ";
            cerr<<"\n";
            assert(false);
        }
        sort(result.begin(),result.end());
        result.erase(unique(result.begin(),result.end()),result.end());
    }else if(!chosen){
        cerr<<"uncolourable\n";
        for(int i:K)cerr<<i<<" ";
        cerr<<"\n";
        assert(false);
    }
    adds[k]+=result.size();
    if(k<=3)cerr<<"initial "<<result.size()<<"\n";
    for(auto &extra:result){
        assert(!extra.empty());
        if(earlier(K,extra))continue;
        solve(mergeSets(K,extra));
    }
}

// Try all possible unions of groups, beginning with at least one
// basis from the final row of 106. Extra, nonmaximal states are safe.
void initial(Set k,int a){
    ++seeds[k.size()];
    solve(k);
    if(k.size()+1>cap)return;
    for(int j=a;j<(int)groups.size();++j){
        Set u=mergeSets(k,groups[j]);
        if(u.size()<=cap&&u!=k)initial(move(u),j+1);
    }
}
int main(){
    setup();
    rotate(groups.begin(),groups.begin()+32,groups.begin()+36);
    for(int j=0;j<4;++j){
        initial(groups[j],j+1);
        report();
    }
    cout<<"known seeds nodes options\n";
    for(int i=3;i<=cap;++i)cout<<i<<" "<<seeds[i]<<" "<<nodes[i]<<" "<<adds[i]<<"\n";
}
