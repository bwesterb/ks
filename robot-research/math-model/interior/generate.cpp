#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Mask = unsigned;
#ifndef KS_INTERIORS
#define KS_INTERIORS 11
#endif
constexpr int Limit = KS_INTERIORS;
using Graph = array<Mask, Limit>;
using Partition = vector<Mask>;
int n;
Mask bit(int i){return 1u << i;}

string encode(const Graph& g, const Partition& order){
    string key(1, char(n+63));
    int left = 0, acc = 0;
    for(int i=0;i<n;++i){
        Mask row = g[countr_zero(order[i])];
        for(int j=0;j<i;++j){
            acc = 2*acc + bool(row & order[j]);
            if(++left==6){
                key.push_back(char(acc+63));
                acc = left = 0;
            }
        }
    }
    if(left) key.push_back(char(63+(acc<<(6-left))));
    return key;
}

void canonical(const Graph& g, Partition cells, string& best){
    // Split cells by numbers of neighbours in each cell.
    while(true){
        int count=cells.size();
        bool changed=false;
        for(int j=0;j<count&&!changed;++j){
            Mask target=cells[j];
            Partition next;
            for(Mask group:cells){
                Mask bucket[Limit+1]{};
                for(Mask u=group;u;u&=u-1)
                    bucket[popcount(g[countr_zero(u)] & target)] |= u&-u;
                for(Mask part:bucket)if(part)next.push_back(part);
            }
            if(next.size()>cells.size()){
                cells.swap(next);
                changed=true;
            }
        }
        if(!changed)break;
    }
    if(int(cells.size())==n){
        string key=encode(g,cells);
        if(best.empty()||key<best)best=key;
        return;
    }
    int k=0;
    while(has_single_bit(cells[k]))++k;
    Mask tried=0;
    for(Mask u=cells[k];u;u&=u-1){
        int x=countr_zero(u);
        bool skip=false;
        for(Mask t=tried;t;t&=t-1){
            int y=countr_zero(t);
            if(!((g[x]^g[y]) & ~(bit(x)|bit(y))))skip=true;
        }
        if(skip)continue;
        tried|=bit(x);
        Partition next=cells;
        next[k]^=bit(x);
        next.insert(next.begin()+k,bit(x));
        canonical(g,next,best);
    }
}

int main(){
    vector<Graph> layer(1);
    for(n=1;n<=Limit;++n){
        set<string> seen;
        vector<Graph> next;
        int covered=0;
        for(const auto& g:layer){
            Mask common[Limit]{};
            for(int i=0;i<n-1;++i)for(int j=0;j<i;++j)
                if(g[i]&g[j])common[i]|=bit(j);
            for(Mask s=0;s<bit(n-1);++s){
                int d=popcount(s);
                bool ok=true;
                for(int i=0;i<n-1;++i){
                    bool neighbour=s&bit(i);
                    if(popcount(g[i])+neighbour<d || (neighbour&&(s&common[i]))){
                        ok=false;
                        break;
                    }
                }
                if(!ok)continue;
                Graph h=g;
                h[n-1]=s;
                for(Mask t=s;t;t&=t-1)h[countr_zero(t)]|=bit(n-1);
                string key;
                canonical(h,{bit(n)-1},key);
                if(!seen.insert(key).second)continue;
                next.push_back(h);
#ifdef KS_MINIMUM_TWO
                // The added vertex attained the new minimum degree.
                if(d >= 2){
#else
                if(s && (Limit <= 11 || n == Limit)){
#endif
                    cout<<key<<'\n';
                    ++covered;
                }
            }
        }
        cerr<<n<<' '<<next.size()<<' '<<covered<<'\n';
        layer.swap(next);
    }
}
