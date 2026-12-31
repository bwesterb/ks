// 057zk. The six remaining bases must be impossible when both centres
// are selected. Test if internal extra pairs could prevent that selection.
#include <bit>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using B=uint32_t;
B bit(int i){return B(1)<<i;}
int low(B t){return countr_zero(t);}
int N,n,p,q,T,X,Y;
int r[30],need[30],slot[16][3];
B core,contexts[16],home[30];
long long records=0,nodes=0,passed=0;
struct Choice{
    int score=1000;
    B picked=0;
};
struct State{
    B adj[30]{},extra[30]{},possible[30]{};
    // k includes one unit for each required but still missing extra.
    int k[30]{};
    int degree(int x)const{
        return 2*r[x]+max(need[x],popcount(extra[x]));
    }
    bool check()const{
        for(int x=0;x<N;x++){
            if(k[x]+r[x]>T-6 || degree(x)>N-19)return false;
            for(B a=extra[x];a;a&=a-1)
                if(k[x]+k[low(a)]>T-4)return false;
        }
        for(int b=0;b<T;b++){
            int d=0,g=T-1;
            for(int x:slot[b]){
                d+=degree(x);
                g+=r[x]-1-k[x];
            }
            if(d>N-12||g<0)return false;
        }
        return true;
    }
    bool can_add(int x,int y)const{
        // No triangle on this edge and no square.
        if(adj[x]&adj[y])return false;
        for(B t=adj[x];t;t&=t-1)
            if(adj[low(t)]&adj[y])return false;
        return true;
    }
    void increase(int x,int y){
        k[x]+=r[y]-(need[x]&&!extra[x]);
        adj[x]|=bit(y);
        extra[x]|=bit(y);
    }
    // Find a transversal with a short list of possible blockers.
    void find(B rem,B chosen,B banned,int score,Choice& best)const{
        if(score>=best.score)return;
        if(!rem){
            best.score=score;
            best.picked=chosen;
            return;
        }
        int i=low(rem);
        for(B t=contexts[i]&~banned;t;t&=t-1){
            int x=low(t);
            find(rem&~home[x],chosen|bit(x),banned|adj[x],
                 score+popcount(possible[x]&chosen),best);
            if(!best.score)return;
        }
    }
    bool solve(){
        ++nodes;
        for(B a=core;a;a&=a-1){
            int x=low(a);
            for(B b=possible[x]&(a&(a-1));b;b&=b-1){
                int y=low(b);
                if(!can_add(x,y)){
                    possible[x]&=~bit(y);
                    possible[y]&=~bit(x);
                }
            }
        }
        Choice best;
        find(bit(6)-1,0,adj[X]|adj[Y],0,best);
        if(!best.score)return false;
        if(best.score==1000)return true;
        for(B a=best.picked;a;a&=a-1){
            int x=low(a);
            for(B b=possible[x]&(a&(a-1));b;b&=b-1){
                int y=low(b);
                possible[x]&=~bit(y);
                possible[y]&=~bit(x);
                State c=*this;
                c.increase(x,y);
                c.increase(y,x);
                if(c.check()&&c.solve())return true;
            }
        }
        return false;
    }
};
int main(){
#ifdef NDEBUG
    return 1;
#endif
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int dx,dy,ne;
    while(cin>>N){
        cin>>n>>p>>q>>dx>>dy>>ne;
        ++records;
        T=p+q+6;
        X=N-2;Y=N-1;
        assert(24<=N&&N<=30&&n<=18&&n<N&&T<=16&&ne<=5);
        core=bit(n)-1;
        int ext[5][2];
        for(int i=0;i<ne;i++)cin>>ext[i][0]>>ext[i][1];
        fill(home,home+N,0);
        State g;
        for(int b=0;b<T;b++){
            contexts[b]=0;
            for(int& x:slot[b]){
                cin>>x;
                assert(cin&&0<=x&&x<N);
                contexts[b]|=bit(x);
                home[x]|=bit(b);
            }
            assert(popcount(contexts[b])==3);
            for(int x:slot[b])g.adj[x]|=contexts[b]&~bit(x);
        }
        for(int x=0;x<N;x++)r[x]=popcount(home[x]);
        for(int x=0;x<N;x++){
            int shared=0;
            for(B t=g.adj[x];t;t&=t-1){
                int y=low(t);
                g.k[x]+=r[y]-1;
                shared+=r[y]>1;
            }
            need[x]=r[x]==1 || shared<=1;
            g.k[x]+=need[x];
        }
        for(int i=0;i<ne;i++){
            int x=ext[i][0],y=ext[i][1];
            g.increase(x,y);
            g.increase(y,x);
        }
        if(!g.check())continue;
        for(int x=0;x<n;x++)g.possible[x]=core&~g.adj[x]&~bit(x);
        if(g.solve()){
            ++passed;
            cout<<records<<'\n';
        }
    }
    assert(cin.eof()&&cout.good());
    cerr<<"records "<<records<<" nodes "<<nodes<<" passed "<<passed<<'\n';
}
