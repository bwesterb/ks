#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
using m=uint32_t;
m bit(int i){return 1u<<i;}
int low(m x){return __builtin_ctz(x);}
int pop(m x){return __builtin_popcount(x);}
#define FOR(i,s) for(m i=0, aux_##i=(s);aux_##i&&(i=low(aux_##i),true);aux_##i&=aux_##i-1)
using rows=array<m,24>;
int n,b;
rows B,hit;
struct State {rows g,can;};
m C=31;
long long calls;
// Any new edge on a path of length two or three creates a new
// triangle or a forbidden quadrangle.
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
// Seek a current singleton extension with as few future conflicts as possible.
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
    best=100;bestset=0;
    for(int i=0;i<5;i++){
        find_trans(S,(bit(b)-1)&~hit[i],C|S.g[i],bit(i),0);
        if(!best)return 0;
    }
    // A counterexample if none of the five singleton rows currently works.
    if(!bestset)return true;
    // Every bad completion adds a pair in bestset. Branch on the first one.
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
    return 0;
}
int main(){
    int c=0,fail=0;long long tot=0,most=0;
    string s;
    while(getline(cin,s)){
        c++;
        n=b=0;B={};hit={};State A{};
        for(int i=0;i<5;i++)A.g[i]=bit((i+1)%5)|bit((i+4)%5);
        istringstream in(s);
        int i,j,k;
        while(in>>i>>j>>k){
            if(b>=6||min({i,j,k})<0||max({i,j,k})>=18||i==j||j==k||i==k)return 2;
            B[b]=bit(i)|bit(j)|bit(k);
            for(int x:{i,j,k}){hit[x]|=bit(b);A.g[x]|=B[b]^bit(x);n=max(n,x+1);}
            b++;
        }
        if(b<3)return 2;
        for(int x=0;x<n;x++){
            if(!hit[x])return 2;
            A.can[x]=bit(n)-1;
        }
        calls=0;
        int r=search(A);
        tot+=calls;most=max(most,calls);
        fail+=bool(r);
        if(r)cout<<c<<" "<<r<<" "<<calls<<" "<<s<<endl;
    }
    cout<<"inputs "<<c<<" failures "<<fail<<" calls "<<tot<<" largest "<<most<<"\n";
    return fail||!c;
}
