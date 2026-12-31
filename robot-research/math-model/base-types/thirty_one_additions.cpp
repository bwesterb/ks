// 056bp39. Complete each of the 78 old graphs by at most four rays.
// Support IDs 0..26 singletons, 27 empty, 28 and above fixed members of D.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
#include <ctime>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using m=unsigned;
using S=bitset<192>;
m bit(int i){return 1u<<i;}
#define each(i,x)for(m _##i=(x);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
struct H{
    int n;
    m g[4]{};
    m in_triangle=0;
    vector<m> choices;
};
// Exact induced graphs up to isomorphism. A four-cycle is impossible.
vector<H> graphs(){
    vector<H> a;
    for(int n=1;n<=4;n++){
        int count=0;
        for(int code=0;code<1<<(n*(n-1)/2);code++){
            H h{};h.n=n;
            int k=0;
            for(int i=0;i<n;++i)for(int j=0;j<i;++j){
                if(code>>k&1){h.g[i]|=bit(j);h.g[j]|=bit(i);}
                ++k;
            }
            bool ok=true;
            array<int,4> p{0,1,2,3};
            while(next_permutation(p.begin(),p.begin()+n)){
                int z=0,d=0;
                for(int i=0;i<n;i++)for(int j=0;j<i;j++){
                    if(h.g[p[i]]&bit(p[j]))z|=1<<d;
                    ++d;
                }
                if(z<code){ok=false;break;}
            }
            if(!ok)continue;
            for(int i=0;i<n;++i)for(int j=0;j<i;++j){
                m q=h.g[i]&h.g[j];
                if(popcount(q)>1)ok=false;
                if((h.g[i]&bit(j))&&q)h.in_triangle|=q|bit(i)|bit(j);
            }
            if(!ok)continue;
            assert(popcount(h.in_triangle)<=3);
            for(m I=0;I<bit(n);++I){
                if(h.in_triangle&&!(I&h.in_triangle))continue;
                bool independent=true;
                each(i,I)if(h.g[i]&I)independent=false;
                if(independent)h.choices.push_back(I);
            }
            ++count;a.push_back(h);
        }
        cerr<<n<<' '<<count<<'\n';
    }
    return a;
}
long long visits=0,tests=0,pending=0;
struct System{
    int index,nc,T;
    m g[27],support[192]{},ban[192]{},forced[192]{};
    bool anchor[192]{},edge[192][192]{};
    S selected[27],take[192],leave[192],choices[4][192],all;
    void read(int z){
        index=z;
        int e;
        assert(cin>>nc>>T>>e);
        T+=28;assert(nc<=192&&T<=192);
        for(auto& x:g)assert(cin>>x);
        for(int i=0;i<nc;i++){
            m c;assert(cin>>c);all.set(i);each(j,c)selected[j].set(i);
        }
        for(int i=0;i<27;i++)support[i]=bit(i);
        for(int i=28;i<T;i++){assert(cin>>support[i]);}
        for(int r=0;r<e;++r){
            int i,j;assert(cin>>i>>j);i+=28;j+=28;
            edge[i][j]=edge[j][i]=true;
            forced[i]|=support[j];forced[j]|=support[i];
        }
        for(int i=0;i<T;i++){
            take[i]=leave[i]=all;
            each(j,support[i]){
                take[i]&=~selected[j];
                ban[i]|=g[j];
                each(k,support[i]&g[j]){
                    anchor[i]=true;
                    leave[i]&=selected[j]|selected[k];
                }
            }
        }
        // Categories are 2*adjacent + common_outside_neighbour.
        // On an edge to a singleton, forced tests whether the
        // unique normal to this fixed ray and the old slot is in D.
        for(int i=0;i<T;i++)for(int j=0;j<T;j++){
            if(i==j&&i>=28)continue;
            if(!edge[i][j]){
                choices[0][i].set(j);
                if(!(support[i]&support[j]))choices[1][i].set(j);
            }
            if(i>=28&&j>=28&&!edge[i][j])continue;
            if(support[i]&ban[j])continue;
            if(j<27&&(forced[i]&bit(j)))continue;
            if(i<27&&(forced[j]&bit(i)))continue;
            if(popcount(support[i]&support[j])>1)continue;
            choices[2][i].set(j);
            if(!(support[i]&support[j]))choices[3][i].set(j);
        }
    }
    int id[4],kind[4][4];
    m U;
    // Intersect masks of old colours extending each outside selection.
    bool test(const H& h){
        ++tests;
        for(m c:h.choices){
            S ok=all;
            for(int i=0;i<h.n;++i){
                int a=id[i];
                if(c&bit(i)){ok&=take[a];continue;}
                ok&=leave[a];
                each(j,h.g[i]&~c&(bit(i)-1)){
                    m z=support[a]&support[id[j]];
                    if(z)ok&=selected[countr_zero(z)];
                }
                if(ok.none())break;
            }
            if(ok.any())return true;
        }
        return false;
    }
    void go(const H& h,S* opts,m done){
        ++visits;
        if(done==U){
            if(test(h))return;
            ++pending;
            cout<<index<<' '<<h.n;
            for(int i=0;i<h.n;++i)cout<<' '<<h.g[i];
            for(int i=0;i<h.n;++i)cout<<' '<<support[id[i]];
            cout<<'\n';
            return;
        }
        int v=-1,rate=1000;
        each(i,U^done){
            int r=int(opts[i].count())-20*popcount(h.g[i]&done)-10*(popcount(h.g[i])==1);
            if(r<rate){rate=r;v=i;}
        }
        m newdone=done|bit(v);
        for(int j=opts[v]._Find_first();j<T;j=opts[v]._Find_next(j)){
            id[v]=j;
            bool valid=true;
            // Every outside vertex must lie in a basis. Once its last
            // neighbour is assigned, check for a mixed edge if needed.
            each(i,newdone&~h.in_triangle)if(!(h.g[i]&~newdone)&&!anchor[id[i]]){
                bool covered=false;
                each(k,h.g[i])if(support[id[i]]&support[id[k]])covered=true;
                if(!covered){valid=false;break;}
            }
            if(!valid)continue;
            S next[4];
            each(i,U^newdone){
                next[i]=opts[i]&choices[kind[v][i]][j];
                if(next[i].none()){valid=false;break;}
            }
            if(valid)go(h,next,newdone);
        }
    }
    void solve(const H& h){
        S opts[4];
        U=bit(h.n)-1;
        for(int i=0;i<h.n;i++){
            for(int j=0;j<h.n;j++)
                kind[i][j]=2*bool(h.g[i]&bit(j))+bool(h.g[i]&h.g[j]);
            for(int t=0;t<T;t++){
                if(popcount(h.g[i])+popcount(support[t])<3)continue;
                if(!h.g[i]&&!anchor[t])continue;
                if(!(h.in_triangle&bit(i))&&!support[t])continue;
                opts[i].set(t);
            }
        }
        go(h,opts,0);
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    auto h=graphs();
    int count=0;
    for(;;){
        int i;assert(cin>>i);
        if(i<0)break;
        ++count;
        System z{};z.read(i);
        for(const auto& q:h)z.solve(q);
        if(count%10==0)cerr<<i<<' '<<visits<<' '<<tests<<' '<<pending<<' '<<double(clock())/CLOCKS_PER_SEC<<'\n';
    }
    cerr<<count<<' '<<visits<<' '<<tests<<' '<<pending<<' '<<double(clock())/CLOCKS_PER_SEC<<'\n';
    assert(count==78&&pending==0);
}
