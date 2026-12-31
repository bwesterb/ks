// 056bp34. Four arbitrary additions after either extreme eight.
// Adapt the two-charge search of 056bp25 to 128-bit palettes.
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
using M=__uint128_t;
using Domains=array<M,3>;
M bit(int i){assert(0<=i&&i<128);return M(1)<<i;}
int pop(M m){return __builtin_popcountll(m)+__builtin_popcountll(m>>64);}
int low(M m){assert(m);return uint64_t(m)?__builtin_ctzll(m):64+__builtin_ctzll(m>>64);}

int metric[3],colors;
struct Slot{
    uint64_t available,old,support,banned;
    int x[3],y[3],d;
};
struct Frame{
    Slot slot[3];
    uint64_t old=0,support=0;
};
vector<Frame> frames;
constexpr long long P=1000000007;
void read_all(){
    int n;
    assert(cin>>colors>>n);
    assert(colors==36||colors==38);
    for(int& v:metric)assert(cin>>v&&1<=v&&v<=2);
    frames.resize(n);
    for(auto& f:frames)for(auto& r:f.slot){
        assert(cin>>r.available>>r.old>>r.support>>r.banned);
        assert(r.available<bit(colors));
        f.old|=r.old;
        f.support|=r.support;
        for(int& v:r.x)assert(cin>>v&&0<=v&&v<P);
        for(int& v:r.y)assert(cin>>v&&0<=v&&v<P);
        assert(cin>>r.d&&0<=r.d&&r.d<P);
    }
}

// Necessary for a relevant contact of slots i,j of disjoint bases.
// Last check uses the product over four sign choices of square roots.
bool permit(const Frame& f,const Frame& g,int i,int j){
    auto &u=f.slot[i],&v=g.slot[j];
    if(u.old||v.old)return false;
    if((f.old&g.support)||(f.support&g.old))return false;
    if(u.banned&v.support)return false;
    using I=long long;
    auto dot=[](const int x[3],const int y[3])->I{
        I z=0;
        for(int k=0;k<3;k++)z+=I(metric[k])*x[k]*y[k];
        return z%P;
    };
    I a=dot(u.x,v.x);
    if(u.d==0&&v.d==0)return !a;
    I b=dot(u.y,v.x),c=dot(u.x,v.y),d=dot(u.y,v.y);
    I k=(a*a+u.d*(b*b%P)-v.d*((c*c+u.d*(d*d%P))%P))%P;
    I l=(2*(a*b-v.d*(c*d%P)))%P;
    return (k*k-u.d*(l*l%P))%P==0;
}

// Replace a colour by one bit per available choice in the first
// basis. Expand palette masks with five tables of eight bits.
struct Expanded{
    M spread[5][256]{},selected[3]{};
    int n=0;
    void prepare(const Frame& f){
        M groups[40]{};
        for(int i=0;i<colors;i++)for(int j=0;j<3;j++)
            if(f.slot[j].available&bit(i)){
                selected[j]|=bit(n);
                groups[i]|=bit(n++);
            }
        for(int h=0;h<5;h++)for(int k=1;k<256;k++)
            spread[h][k]=spread[h][k&(k-1)]|groups[8*h+low(k)];
    }
    M expand(uint64_t q)const{
        return spread[0][q&255]|spread[1][(q>>8)&255]|spread[2][(q>>16)&255]
            |spread[3][(q>>24)&255]|spread[4][q>>32];
    }
};

struct Charge{
    M two,one;
    int total,id;
    bool operator<(const Charge& other)const{
        return tie(total,two,one)>tie(other.total,other.two,other.one);
    }
};
struct Groups{
    vector<Charge> list;
    vector<int> start;
    void combine(){
        sort(list.begin(),list.end());
        for(int i=0;i<int(list.size());i++)
            if(!i||list[i-1]<list[i])start.push_back(i);
        start.push_back(int(list.size()));
    }
    int size()const{return int(start.size())-1;}
    const Charge& operator[](int i)const{return list[start[i]];}
};

long long roots=0,records=0,passes=0,small=0,survivors=0;
unsigned covers[3][9]{};
struct Record{
    int frame;
    Domains masks;
};

// Can a single contact cell per pair cover all feasible tuples?
bool cover(const Record& x,const Record& y,const Record& z){
    unsigned live=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)
        if(x.masks[i]&y.masks[j]&z.masks[k])live|=1u<<(i+3*j+9*k);
    if(pop(live)>9)return false;
    ++small;
    auto &f=frames[x.frame],&g=frames[y.frame],&h=frames[z.frame];
    for(int i=-1;i<9;i++)if(i<0||permit(f,g,i%3,i/3)){
        unsigned missing=live&~(i<0?0:covers[0][i]);
        if(pop(missing)>6)continue;
        for(int j=-1;j<9;j++)if(j<0||permit(f,h,j%3,j/3)){
            unsigned ask=missing&~(j<0?0:covers[1][j]);
            if(!ask)return true;
            if(pop(ask)>3)continue;
            for(int k=0;k<9;k++)
                if(!(ask&~covers[2][k])&&permit(g,h,k%3,k/3))return true;
        }
    }
    return false;
}

void solve(int first){
    auto& f=frames[first];
    Expanded p{};
    p.prepare(f);
    int n=p.n;
    if(n*2>5*colors){assert(!f.old);return;}
    ++roots;
    M all=bit(n)-1;
    Groups other,pivot;
    vector<Record> table;
    auto record=[&](int fid,Domains x,M solved){
        for(auto& q:x)q|=solved;
        int id=int(table.size());
        table.push_back({fid,x});
        M d=all&~(x[0]|x[1]|x[2]);
        M s[3];
        for(int i=0;i<3;i++)s[i]=x[i]&~(x[(i+1)%3]|x[(i+2)%3]);
        M a=d|s[0]|s[1]|s[2];
        int price=pop(a)+pop(d);
        other.list.push_back({d,a,price,id});
        for(int j=0;j<3;j++)
            pivot.list.push_back({d|s[j],a,price+pop(s[j]),id});
    };

    // Try no restriction and then each relevant possible contact.
    for(int i=first;i<int(frames.size());i++){
        const Frame& h=frames[i];
        Domains x;
        M solved=0;
        for(int j=0;j<3;j++){
            x[j]=p.expand(h.slot[j].available);
            if(h.slot[j].old)solved|=x[j];
        }
        record(i,x,solved);
        for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(permit(f,h,a,b)){
            Domains y=x;
            y[b]&=~p.selected[a];
            record(i,y,solved);
        }
    }
    records+=table.size();
    other.combine();
    pivot.combine();
    vector<int> with[2][100];
    int max_two=0;
    for(int i=0;i<other.size();i++){
        max_two=max(max_two,pop(other[i].two));
        for(M t=other[i].two;t;t&=t-1)with[0][low(t)].push_back(i);
        for(M t=other[i].one;t;t&=t-1)with[1][low(t)].push_back(i);
    }

    // Every palette entry must receive two charges. At most one
    // distinguished singleton is charged twice, as in 056bp24.
    for(int u=0;u<pivot.size();u++){
        auto& a=pivot[u];
        if(a.total+2*other[0].total<2*n)break;
        for(int i=0;i<other.size();i++){
            auto& b=other[i];
            if(a.total+2*b.total<2*n)break;
            M need2=all&~(a.one|b.one);
            M need1=all&~(a.two|b.two|(a.one&b.one));
            assert(need1);
            if(pop(need2)>max_two)continue;
            int missing=pop(need1)+pop(need2);
            if(missing>b.total)continue;
            // Select the shortest index at a required entry.
            const vector<int>* ids=nullptr;
            int group=need2?0:1;
            for(M t=need2?need2:need1;t;t&=t-1){
                auto& v=with[group][low(t)];
                if(!ids||v.size()<ids->size())ids=&v;
            }
            for(auto it=lower_bound(ids->begin(),ids->end(),i);it!=ids->end();++it){
                int j=*it;
                auto& c=other[j];
                if(c.total<missing)break;
                if((need2&~c.two)||(need1&~c.one))continue;
                for(int r=pivot.start[u];r<pivot.start[u+1];r++)
                    for(int s=other.start[i];s<other.start[i+1];s++)
                        for(int t=other.start[j];t<other.start[j+1];t++){
                            ++passes;
                            if(cover(table[pivot.list[r].id],table[other.list[s].id],
                                     table[other.list[t].id]))++survivors;
                        }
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
    for(int i=0;i<int(frames.size());i++)solve(i);
    printf("%lld %lld %lld %lld %lld %.3f CPU seconds\n",
           roots,records,passes,small,survivors,double(clock())/CLOCKS_PER_SEC);
    assert(!survivors);
}
