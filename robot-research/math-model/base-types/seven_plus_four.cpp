// 056bp25. Read the palette masks from seven_plus_four.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <iostream>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using M=uint64_t;
using Domains=array<M,3>;
M bit(int i){assert(0<=i&&i<64);return M(1)<<i;}
int pop(M m){return __builtin_popcountll(m);}
int low(M m){assert(m);return __builtin_ctzll(m);}

struct Slot{M available,old,support,banned;};
struct Frame{
    int start,first;
    Slot slot[3];
    M old=0,support=0;
};
vector<Frame> frames;

void read_all(){
    int m;
    assert(cin>>m && m==1866);
    frames.resize(m);
    for(auto& f:frames){
        assert(cin>>f.start>>f.first);
        for(auto& r:f.slot){
            assert(cin>>r.available>>r.old>>r.support>>r.banned);
            assert(r.available<bit(24));
            f.old|=r.old;
            f.support|=r.support;
        }
    }
}

// Replace each palette colour by one bit per available choice in
// the distinguished basis. Use three lookup tables of eight bits.
struct Expanded{
    M spread[3][256]{},selected[3]{};
    int n=0;
    void prepare(const Frame& f){
        M groups[24]{};
        for(int i=0;i<24;i++)for(int j=0;j<3;j++)
            if(f.slot[j].available&bit(i)){
                if(n==60){++n;return;}
                selected[j]|=bit(n);
                groups[i]|=bit(n++);
            }
        for(int h=0;h<3;h++)for(int k=1;k<256;k++)
            spread[h][k]=spread[h][k&(k-1)]|groups[8*h+low(k)];
    }
    M expand(M q)const{
        return spread[0][q&255]|spread[1][(q>>8)&255]|spread[2][q>>16];
    }
};

struct Charge{
    M two,one;
    int total,id;
    bool operator<(const Charge& other)const{
        return total>other.total;
    }
};

long long roots=0,records=0,passes=0,small=0,survivors=0;
unsigned covers[3][9]{};

// Could a single forbidden cell per pair cover all feasible tuples?
bool cover(const Domains& x,const Domains& y,const Domains& z){
    unsigned live=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)
        if(x[i]&y[j]&z[k])live|=1u<<(i+3*j+9*k);
    if(pop(live)>9)return false;
    ++small;
    for(unsigned a:covers[0]){
        unsigned missing=live&~a;
        if(pop(missing)>6)continue;
        for(unsigned b:covers[1]){
            unsigned ask=missing&~b;
            if(pop(ask)>3)continue;
            for(unsigned c:covers[2])if(!(ask&~c))return true;
        }
    }
    return false;
}

void solve(const Frame& f){
    Expanded p{};
    p.prepare(f);
    int n=p.n;
    if(n>60){assert(!f.old);return;}
    ++roots;
    M all=bit(n)-1;
    vector<Charge> other,pivot;
    vector<Domains> table;

    auto record=[&](Domains x,M solved){
        // An available old ray settles this basis without conflict.
        for(auto& q:x)q|=solved;
        int id=int(table.size());
        table.push_back(x);
        M d=all&~(x[0]|x[1]|x[2]);
        M s[3];
        for(int i=0;i<3;i++)s[i]=x[i]&~(x[(i+1)%3]|x[(i+2)%3]);
        M a=d|s[0]|s[1]|s[2];
        int price=pop(a)+pop(d);
        other.push_back({d,a,price,id});
        for(int j=0;j<3;j++)pivot.push_back({d|s[j],a,price+pop(s[j]),id});
    };

    // For any remaining basis try no restriction, then each possibly
    // relevant contact with f. Retain the old-ray and square tests.
    for(int i=f.start;i<int(frames.size());i++){
        const Frame& h=frames[i];
        Domains x;
        M solved=0;
        for(int j=0;j<3;j++){
            x[j]=p.expand(h.slot[j].available);
            if(h.slot[j].old)solved|=x[j];
        }
        record(x,solved);
        if((f.support&h.old)||(f.old&h.support))continue;
        for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            if(f.slot[a].old||h.slot[b].old)continue;
            if(f.slot[a].banned&h.slot[b].support)continue;
            Domains y=x;
            y[b]&=~p.selected[a];
            record(y,solved);
        }
    }
    records+=table.size();
    sort(other.begin(),other.end());
    sort(pivot.begin(),pivot.end());
    vector<int> with[2][60];
    int max_two=0;
    for(int i=0;i<int(other.size());i++){
        max_two=max(max_two,pop(other[i].two));
        for(M t=other[i].two;t;t&=t-1)with[0][low(t)].push_back(i);
        for(M t=other[i].one;t;t&=t-1)with[1][low(t)].push_back(i);
    }

    // Every palette entry must receive two charges. At most one
    // distinguished singleton is charged twice, as in 056bp24.
    for(auto& a:pivot){
        if(a.total+2*other.front().total<2*n)break;
        for(int i=0;i<int(other.size());i++){
            auto& b=other[i];
            if(a.total+2*b.total<2*n)break;
            M need2=all&~(a.one|b.one);
            M need1=all&~(a.two|b.two|(a.one&b.one));
            assert(need1);
            if(pop(need2)>max_two)continue;
            int missing=pop(need1)+pop(need2);
            if(missing>b.total)continue;
            // Select the shortest list among colours needing two
            // units, or among those needing one if there is no such.
            const vector<int>* ids=nullptr;
            int group=need2?0:1;
            for(M t=need2?need2:need1;t;t&=t-1){
                auto& v=with[group][low(t)];
                if(!ids||v.size()<ids->size())ids=&v;
            }
            for(auto it=lower_bound(ids->begin(),ids->end(),i);it!=ids->end();++it){
                auto& c=other[*it];
                if(c.total<missing)break;
                if((need2&~c.two)||(need1&~c.one))continue;
                ++passes;
                if(cover(table[a.id],table[b.id],table[c.id]))++survivors;
            }
        }
    }
}

int main(){
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++){
        unsigned m=1u<<(i+3*j+9*k);
        covers[0][i+3*j]|=m;
        covers[1][i+3*k]|=m;
        covers[2][j+3*k]|=m;
    }
    read_all();
    for(auto& f:frames)if(f.first)solve(f);
    printf("%lld %lld %lld %lld %lld %.3f CPU seconds\n",
           roots,records,passes,small,survivors,double(clock())/CLOCKS_PER_SEC);
    assert(!survivors);
}
