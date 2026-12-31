// Ten geometric bases, threefold forced one with a fully shared outer basis.
// Outer rows F=(0,4,8), B_i=(3i,3i+1,3i+2), C_j=(9+3j,10+3j,11+3j).
// The three wings use 18..23 in order and the threefold 24.
#include "../squared_intervals.hpp"
#include <iostream>
#include <cassert>
#include <bitset>
#include <algorithm>
using namespace std;
struct Search {
    unsigned g[25]{};
    cosine::Test t;
    int a[3][3]{},cnt[6]{};
    static constexpr int x(int i){return i*4;}
    static constexpr int c(int j,int i){return 9+3*j+i;}
    void join(int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;}
    void f(int i,int j,int k){join(i,j);join(i,k);join(j,k);}
    bool ok(){
        for(int i=0;i<25;++i)for(int j=0;j<i;++j){
            unsigned h=g[i]&g[j];
            if(__builtin_popcount(h)>1)return false;
        }
        int base=0;for(int i=0;i<25;++i)for(int j=0;j<i;++j)if((g[i]>>j&1) && (g[i]&g[j]))base++;
        return base==30;
    }
    using Edges=bitset<99>;
    int I[99],J[99],E;
    vector<Edges> rows,wits[15];
    int req[25][25]{},r=0;
    void mandatory(int i,int j){join(i,j);req[i][j]=req[j][i]=++r;}
    Edges at[25];
    static constexpr unsigned bit(int i){return 1u<<i;}
    bool allowed(int i,int j)const{
        if(g[i]&g[j])return false;
        for(auto s=g[i];s;s&=s-1)
            if(g[__builtin_ctz(s)]&g[j])return false;
        return true;
    }
    void potential(int i,int j){
        if(!allowed(i,j))return;
        I[E]=i;J[E]=j;E++;
    }
    void add_trial(unsigned m,int b){
        Edges e;
        for(int p=0;p<E;p++)if((m&bit(I[p]))&&(m&bit(J[p])))e.set(p);
        if(b)wits[b-1].push_back(e);else rows.push_back(e);
    }
    // Every mandatory edge and every optional edge already chosen must
    // have a trial violating that edge only. Branch on a shortest
    // uncovered trial, requiring enough contacts in the C rows.
    void visit(Edges free,Edges chosen){
        ++cnt[3];
        int few=100;
        Edges options,alone;
        for(auto& list:wits){
            bool ok=false;
            for(auto& row:list)if((row&chosen).none()){ok=true;break;}
            if(!ok)return;
        }
        for(int i=9;i<18;i++)if(int(__builtin_popcount(g[i])+(at[i]&free).count())<4)return;

        for(auto& row:rows)if((row&chosen).none()){
            Edges ok=row&free;
            int k=ok.count();
            if(!k)return;
            if(k<few){few=k;options=ok;}
        }
        else {
            auto h=row&chosen;
            if(h.count()==1)alone|=h;
        }
        if(alone!=chosen)return;
        if(!options.any()){
            for(int i=9;i<18;i++)if(__builtin_popcount(g[i])<4)return;

            ++cnt[4];if(t.refuted(25,g,1))return;
            ++cnt[5];return;
        }
        for(int p=0;p<E;++p)if(options[p]){
            free.reset(p);
            int i=I[p],j=J[p];
            join(i,j);
            Edges back=free;
            for(int q=0;q<E;q++)if(back[q]&&!allowed(I[q],J[q]))back.reset(q);
            visit(back,chosen|Edges{}.set(p));
            g[i]^=bit(j);g[j]^=bit(i);
        }
    }
    // Starting from one ray per wing, select one x_i, then fill
    // the two other B rows and all three C rows. b records a single
    // mandatory violation. Trials at b=0 must be hit by optional edges.
    void trials(int k,unsigned m,int b=0){
        if(k==7){add_trial(m,b);return;}
        if(k==0){
            for(int i=0;i<3;i++)trials(1,m|bit(x(i)));
            return;
        }
        if(k<=3&&(m&bit(x(k-1)))){trials(k+1,m,b);return;}
        int f=(k-1)*3;
        for(int i=f;i<f+3;i++){
            unsigned h=m&g[i];
            if(!h)trials(k+1,m|bit(i),b);
            else if(!b && !(h&(h-1)) && req[i][__builtin_ctz(h)])
                trials(k+1,m|bit(i),req[i][__builtin_ctz(h)]);
        }
    }
    // Contact from x_j uses slot j at C_j. The two others coincide
    // on one of the remaining slots exactly when bit j of rep is set.
    void test(int rep){
        fill(g,g+25,0);r=0;for(auto& u:req)fill_n(u,25,0);
        f(0,4,8);
        for(int i=0;i<3;i++){
            f(3*i,3*i+1,3*i+2);f(18+2*i,19+2*i,24);f(c(i,0),c(i,1),c(i,2));
            mandatory(x(i),c(i,i));
            for(int j=0;j<3;j++)if(i!=j){
                mandatory(3*i+j,18+a[i][j]);
                mandatory(3*i+j,c(j, (rep>>j&1)?min(i,3-i-j):i));
            }
        }
        assert(r==15);
        ++cnt[0];if(!ok())return;
        ++cnt[1];E=0;
        for(int j=18;j<24;j++){
            for(int i=0;i<3;i++)potential(x(i),j);
            for(int i=9;i<18;i++)potential(i,j);
        }
        for(int i=9;i<18;i++)for(int j=9;j<i;j++)
            if(i/3!=j/3)potential(i,j);
        rows.clear();for(auto& l:wits)l.clear();
        for(auto& mask:at)mask.reset();
        for(int i=0;i<E;i++){at[I[i]].set(i);at[J[i]].set(i);}
        for(int p=0;p<8;p++)trials(0,bit(18+(p&1))|bit(20+(p>>1&1))|bit(22+(p>>2)));
        for(auto& r:rows)if(r.none())return;
        ++cnt[2];
        Edges avail;
        for(int i=0;i<E;i++)avail.set(i);
        visit(avail,Edges{});
    }
    // Assign anchors to the six private B slots, opening each wing
    // at its first mate on first use. Both slots need different wings.
    void pick(int p,int labels){
        if(p==9){for(int rep=0;rep<8;++rep)test(rep);return;}
        int i=p/3,j=p%3;if(i==j){pick(p+1,labels);return;}
        for(int v=0;v<=min(labels,5);v++){
            bool skip=false;for(int k=0;k<j;k++)if(k!=i&&a[i][k]/2==v/2)skip=true;
            if(skip)continue;
            a[i][j]=v;pick(p+1,max(labels,v+2-v%2));
        }
    }
};
int main(){
    Search s;
    s.pick(0,0);
    for(int x:s.cnt)cout<<x<<' ';
    cout<<endl;
    assert(s.cnt[5]==0);
}
