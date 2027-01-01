// Four additional bases when the two centres are perpendicular.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include "log_bounds.hpp"
namespace {
using namespace std;
using Mask=unsigned;
constexpr int Limit=12;
constexpr Mask bit(int i){return 1u<<i;}
int cyclic(int i){return i%3+1;}
int n,q[Limit]; // signs of x,y are negative at bits 0,1 respectively
#include "log_order.hpp"

struct Slot {
    int i,plane; // 0 interior, else leaf on indicated plane
};
struct Frame {
    int size;
    Slot slot[3];
};
Frame frame[4];
struct Link {
    int i,j,h; // h=0 perpendicularity, h>0 projection class
    bool operator<(const Link&b)const{
        return array{i,j,h}<array{b.i,b.j,b.h};
    }
    bool operator==(const Link&)const=default;
};
using Row=vector<Link>;
vector<Row> rows;
struct Order {
    Mask g[Limit]{},forbid[4][Limit]{};
    LogOrder z;
    Order(){z.fill();}
    bool equal(int h,int i,int j)const{
        int d=q[i]^q[j];
        return z.row[h].eq[2*i]&bit(2*j+int(d && d!=h));
    }
    bool possible_edge(int i,int j)const{
        if(g[i]&bit(j))return true;
        for(Mask m=g[i];m;m&=m-1)if(g[countr_zero(m)]&g[j])return false;
        return true;
    }
    bool impose(Link e) {
        auto [i,j,h]=e;
        int d=q[i]^q[j];
        if(h)z.merge(h,d,i,j);
        else if(!(g[i]&bit(j))){
            if(!d||!possible_edge(i,j))return false;
            z.edge(d,i,j);
            g[i]|=bit(j);g[j]|=bit(i);
        }
        if(!z.ok())return false;
        for(int a=0;a<n;a++)for(int b=0;b<a;b++){
            int d=q[a]^q[b];
            int same=0;
            for(int t=1;t<=3;t++)if(equal(t,a,b)){
                if(forbid[t][a]&bit(b))return false;
                if(d==0||d==t){
                    if(g[a]&g[b])return false;
                    if(++same>1)return false;
                }
            }
        }
        return true;
    }
    int status(Link e)const{
        auto [i,j,h]=e;
        if(forbid[h][i]&bit(j))return -1;
        if(h ? equal(h,i,j) : bool(g[i]&bit(j)))return 1;
        if(!h&&!possible_edge(i,j))return -1;
        return z.allowed(h,q[i]^q[j],i,j)?0:-1;
    }
};

uint64_t shapes=0,nodes=0,terminal=0,forms_count=0;
log_bounds::Check<Limit> check;
void finish(const Order&o){
    ++terminal;
    check.init(n);
    for(int i=0;i<n;++i)for(int h=0;h<=3;++h)for(int j=0;j<i;++j){
        int d=q[i]^q[j];
        if(!h){
            if(o.g[i]&bit(j))check.edge(d,i,j);
        }else if(o.equal(h,i,j))check.merge(h,d,i,j);
    }
    if(!check.refuted(24)){
        cerr<<"Unresolved at terminal "<<terminal<<endl;
        throw 1;
    }
}
// Each row of choices needs at least one of its possible conflicts.
void dfs(Order&o){
    ++nodes;
    const Row* target=nullptr;
    int best=99;
    for(auto&r:rows){
        int num=0;
        for(auto c:r){
            int s=o.status(c);
            if(s==1){num=99;break;}
            if(!s&&++num>=best)break;
        }
        if(num<best){
            if(!num)return;
            best=num;target=&r;
            if(best==1)break;
        }
    }
    if(!target){finish(o);return;}
    for(auto c:*target)if(!o.status(c)){
        Order u=o;
        if(u.impose(c))dfs(u);
        o.forbid[c.h][c.i]|=bit(c.j);
    }
}
// A side slot replaces its interior representative by its negative
// reciprocal in one coordinate, and has zero in the other coordinate.
void add(Row&r,Slot s,Slot t){
    int i=max(s.i,t.i),j=min(s.i,t.i),d=q[i]^q[j];
    if(!s.plane&&!t.plane&&d)r.push_back({i,j,0});
    for(int h=1;h<=2;h++){
        if((s.plane&&s.plane!=h)||(t.plane&&t.plane!=h))continue;
        bool opposite=d&&d!=h;
        if(opposite ^ bool(s.plane) ^ bool(t.plane))r.push_back({i,j,h});
    }
}
void choices(int b,Slot* a){
    if(b<4){
        for(int i=0;i<frame[b].size;i++){
            a[b]=frame[b].slot[i];
            choices(b+1,a);
        }
        return;
    }
    Row r;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(r,a[i],a[j]);
    sort(r.begin(),r.end());
    r.erase(unique(r.begin(),r.end()),r.end());
    rows.push_back(r);
}

int form[4];
void prepare(){
    ++shapes;
    Order o;
    for(int i=0;i<4;i++){
        Frame& f=frame[i];
        int h=form[i]<4?0:form[i]<6?3:form[i]<8?2:1;
        int m=h?2:3;
        f.size=(h==3?2:3);
        if(h&&h!=3)f.slot[2]={f.slot[0].i,h};
        for(int j=0;j<m;j++)for(int k=0;k<j;k++){
            int u=max(f.slot[j].i,f.slot[k].i),v=min(f.slot[j].i,f.slot[k].i);
            if(!o.impose({u,v,0}))return;
            if(h&&!o.impose({u,v,h}))return;
        }
    }
    rows.clear();
    Slot a[4];choices(0,a);
    stable_sort(rows.begin(),rows.end(),[](auto&x,auto&y){return x.size()<y.size();});
    dfs(o);
}

// Assign each interior occurrence to an earlier ray in its quadrant
// or introduce a fresh ray. No side slot is counted as an interior.
void identify(int i,int j,int used){
    if(i==4){n=used;prepare();return;}
    int h=form[i];
    int mask=h<4?(15^bit(h)):h==4?9:h==5?6:h==6?5:h==7?10:h==8?3:12;
    if(j==4){identify(i+1,0,used);return;}
    if(!(mask&bit(j))){identify(i,j+1,used);return;}
    for(int u=0;u<=used;u++){
        if(u<used&&q[u]!=j)continue;
        assert(u<Limit);
        q[u]=j;
        frame[i].slot[popcount(unsigned(mask)&(bit(j)-1))]={u,0};
        identify(i,j+1,used+(u==used));
    }
}
// Forms 0 to 3 omit that quadrant. Forms 4,5 have a horizontal
// slot. Forms 6,7 fix the x sign, forms 8,9 the y sign.
void forms(int i,int common){
    if(i==4){
        if(common)return;
        // Quotient by the eight permutations of quadrants.
        for(int s=0;s<4;s++)for(int t=0;t<2;t++){
            array<int,4> f{};
            for(int j=0;j<4;j++){
                int k=form[j];
                auto image=[&](int x){
                    return (t?2*(x&1)+(x>>1):x)^s;
                };
                if(k<4)f[j]=image(k);
                else if(k<6)f[j]=4+int(image(k-4)==1||image(k-4)==2);
                else {
                    int axis=(k-6)/2^t;
                    int sign=(k&1)^((s>>axis)&1);
                    f[j]=6+2*axis+sign;
                }
            }
            sort(f.begin(),f.end());
            if(lexicographical_compare(f.begin(),f.end(),form,form+4))return;
        }
        ++forms_count;
        identify(0,0,0);
        return;
    }
    for(int j=i?form[i-1]:0;j<10;j++){
        form[i]=j;
        forms(i+1,common&(j<4?15^bit(j):j==4?9:j==5?6:15));
    }
}
}
int main(){
    check.table.read(cin);
    forms(0,15);
    cout<<"Forms "<<forms_count<<" identifications "<<shapes
        <<" nodes "<<nodes<<" terminals "<<terminal
        <<" boxes "<<check.nodes<<endl;
}
