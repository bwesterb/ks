#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <tuple>
#include <vector>
#include <string>
using namespace std;
using m=uint32_t;
m bit(int i){return 1u<<i;}
int low(m x){return __builtin_ctz(x);}
int pop(m x){return __builtin_popcount(x);}
#define FOR(i,s) for(m i=0, aux_##i=(s);aux_##i&&(i=low(aux_##i),true);aux_##i&=aux_##i-1)
using rows=array<m,24>;
int n,b;
m F;
rows B,hit;
struct State {rows g,can;};
m C=31;
long long calls,labels;
// Delete edges that would produce a new triangle or a square.
void redo(State&S){
    rows two;
    for(int i=0;i<n;i++){
        m q=bit(i)|S.g[i];
        FOR(j,S.g[i])q|=S.g[j];
        two[i]=q;
    }
    for(int i=0;i<n;i++){
        m q=two[i];
        FOR(j,S.g[i])q|=two[j];
        S.can[i]&=~q;
    }
}
int best;
m bestset;
// Seek a current extension with fewest possible future conflicts.
void find_trans(const State&S,m left,m used,m chosen,int cost){
    if(!left){best=cost;bestset=chosen;return;}
    m choices=0;int least=4;
    FOR(i,left){
        m q=B[i]&~used;
        int count=pop(q);
        if(!count)return;
        if(count<least){least=count;choices=q;}
    }
    FOR(x,choices){
        int c=cost+pop(chosen&S.can[x]);
        if(c>=best)continue;
        find_trans(S,left&~hit[x],used|S.g[x]|bit(x),chosen|bit(x),c);
        if(!best)return;
    }
}

bool search(State&S){
    ++calls;
    redo(S);
    if(b>=4)for(int i=5;i<n;i++)if(pop(S.g[i]|S.can[i])<3)return false;
    best=100;
    FOR(p,F){
        if(p==10)find_trans(S,bit(b)-1,C,0,0);
        else{
            int i=p<5?p:(p-1)%5,j=p<5?p:(p+1)%5;
            find_trans(S,(bit(b)-1)&~(hit[i]|hit[j]),C|S.g[i]|S.g[j],bit(i)|bit(j),0);
        }
        if(!best)return false;
    }
    if(best==100){
        // Three pair rows and no singletons missing on the five-base side.
        // Each of the three pairs must be possible with any three of the
        // five bases (055b). A violation persists when adding more edges.
        if(b==5&&!(F&C)&&pop(F)==3){
            FOR(p,F){
                int x=(p-1)%5,y=(p+1)%5;
                for(m H=1;H<bit(b);H++)if(pop(H)==3){
                    best=100;
                    find_trans(S,H&~(hit[x]|hit[y]),C|S.g[x]|S.g[y],bit(x)|bit(y),0);
                    if(best==100)return false;
                }
            }
        }
        return true;
    }
    m D=bestset;
    while(D){
        int i=low(D);D&=D-1;
        FOR(j,D&S.can[i]){
            State child=S;
            child.g[i]|=bit(j);child.g[j]|=bit(i);
            if(search(child))return true;
            S.can[i]^=bit(j);S.can[j]^=bit(i);
        }
    }
    return false;
}

array<int,24> colors;
array<int,24> prevBlock;
vector<int> orderV;
bool assignC(State &S,int q){
    if(q==(int)orderV.size()){
        ++labels;
        State T=S;
        for(int i=0;i<n;i++)T.can[i]=i>=5?(bit(n)-1)&~C:m(0);
        return search(T);
    }
    int x=orderV[q];
    // Vertices with equal incidence masks are interchangeable.
    int last=q&&hit[orderV[q-1]]==hit[x]?colors[orderV[q-1]]:0;
    for(int z=last;z<=5;z++){
        colors[x]=z;
        // An entire base of three private exterior rays is interchangeable
        // with each earlier such base. Compare sorted colour triples.
        if(prevBlock[q]>=0){
            int p=prevBlock[q];
            if(tie(colors[orderV[p-2]],colors[orderV[p-1]],colors[orderV[p]])>
               tie(colors[orderV[q-2]],colors[orderV[q-1]],colors[x]))continue;
        }
        if(z){
            int c=z-1;
            if(!(S.can[x]&bit(c)))continue;
            State A=S;
            A.g[x]|=bit(c);A.g[c]|=bit(x);
            redo(A);
            if(assignC(A,q+1))return true;
        }else if(assignC(S,q+1))return true;
    }
    return false;
}

int main(){
    array<long long,6> total{},count{},fail{},maxcalls{},labelings{};
    string s;
    while(getline(cin,s)){
        n=5;b=0;B={};hit={};State A{};
        for(int i=0;i<5;i++)A.g[i]=bit((i+1)%5)|bit((i+4)%5);
        istringstream in(s);
        int i,j,k;
        if(!(in>>F)||!F||F>=bit(11))return 2;
        while(in>>i>>j>>k){
            if(b>=5||min({i,j,k})<0||max({i,j,k})>=20||i==j||j==k||i==k)return 2;
            B[b]=bit(i)|bit(j)|bit(k);
            for(int x:{i,j,k}){
                hit[x]|=bit(b);A.g[x]|=B[b]^bit(x);n=max(n,x+1);
            }
            b++;
        }
        if(!b||(b>=4&&F>=bit(10)))return 2;
        orderV.clear();
        for(int x=0;x<n;x++){
            A.can[x]=bit(n)-1;
            if(x>=5&&!(A.g[x]&C))orderV.push_back(x);
        }
        stable_sort(orderV.begin(),orderV.end(),[](int a,int b){return hit[a]<hit[b];});
        prevBlock.fill(-1);
        int prev=-1;
        for(int q=2;q<(int)orderV.size();q++){
            m z=hit[orderV[q]];
            if(hit[orderV[q-2]]==z&&pop(z)==1){prevBlock[q]=prev;prev=q;}
        }
        calls=labels=0;
        redo(A);
        bool failed=assignC(A,0);
        if(failed)cout<<"FAIL "<<s<<endl;
        fail[b]+=failed;
        count[b]++;
        labelings[b]+=labels;
        total[b]+=calls;
        maxcalls[b]=max(maxcalls[b],calls);
    }
    for(int i=1;i<=5;i++)
        cout<<i<<" "<<count[i]<<" "<<labelings[i]<<" "<<total[i]<<" "
            <<maxcalls[i]<<" "<<fail[i]<<"\n";
    for(int i=1;i<=5;i++)if(fail[i]||!count[i])return 1;
    return 0;
}
