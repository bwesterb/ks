// 056bp8. Order the directions in the plane normal to x.
// Vertices 0..5 are partners of x, 6 is y, 7 and 8 its
// two mates, 9 its unique outside blocker. Vertices 10..19
// are the ten blockers of 0..5. Horizontal labels at v are
// x=20 and 21..20+nb. The external pole v is 21+nb.
#include <algorithm>
#include <array>
#include "../squared_intervals.hpp"
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using U=unsigned;
using F=array<int,3>;
using M=array<U,25>;
using E=__uint128_t;
inline U b(int i){return U(1)<<i;}
inline E em(int i){return E(1)<<i;}
int low(E x){return ((uint64_t)x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int sizee(E x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int pop(U q){return __builtin_popcount(q);}
int fst(U q){return __builtin_ctz(q);}
template<class Fn>void each(U q,Fn f){for(;q;q&=q-1)f(fst(q));}
void join(M&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
void away(M&g,int i,int j){g[i]^=b(j);g[j]^=b(i);}
int gap(int i,int j){return min(abs(i-j),20-abs(i-j));}
bool admit(const M& g,int i,int j){
    if((g[i]&(g[j]|b(j))))return false;
    for(U q=g[i];q;q&=q-1)if(g[fst(q)]&g[j])return false;
    return true;
}
int nb;
long long left;
long long bare,legal,trials,branch,sol;
struct Check{
    M g{};
    int pos[25]{},tag[25]{};
    U group[6]{},inc[25]{};
    E opt[25][25]{},all=0;
    int a[100]{},d[100]{},m=0;
    vector<E> clauses;
    // Select active rays covering the six bases outside the three
    // pairs at x. Record the options for preventing an assignment
    // when it extends to the three pairs, indexed by the hit mask.
    bool select(int r,U chosen=0,U hit=0,E forbid=0){
        if(r==6){
            if(!forbid)return false;
            clauses.push_back(forbid);return true;
        }
        if(chosen&group[r])return select(r+1,chosen,hit,forbid);
        for(U t=group[r];t;t&=t-1){
            int i=fst(t);
            if(chosen&g[i])continue;
            U now=hit|(g[i]&63);
            if(now&(now>>1)&21)continue;
            E add=forbid;
            each(chosen,[&](int j){add|=opt[i][j];});
            if(!select(r+1,chosen|b(i),now,add))return false;
        }
        return true;
    }
    // Branch on an uncut assignment with fewest available edges.
    void visit(E free,E used){
        ++branch;E ask=0;int few=101;
        for(auto c:clauses)if(!(c&used)){
            E t=free&c;int k=sizee(t);
            if(!k)return;
            if(k<few){few=k;ask=t;}
        }
        if(!ask){
            ++sol;
            static cosine::Test tst;
            if(!tst.refuted(22+nb,g.data(),1))++left;
            return;
        }
        for(;ask;ask&=ask-1){
            int e=low(ask),i=a[e],j=d[e];
            free&=~em(e);
            if(!admit(g,i,j))continue;
            join(g,i,j);
            visit(free,used|em(e));
            away(g,i,j);
        }
    }
    void run(){
        ++bare;
        for(int i=0;i<6;i++)join(g,i,i^1);
        for(int i=0;i<6;i++)join(g,i,20);
        for(int i=7;i<=19;i++)join(g,i,tag[i]);
        join(g,20,6);for(int i=20;i<=20+nb;i++)join(g,i,21+nb);
        group[5]=b(6)|b(7)|b(8);
        for(int t=0;t<6;t++){
            if(pop(group[t])!=3)return;
            each(group[t],[&](int i){
                inc[i]|=b(t);g[i]|=group[t]^b(i);
            });
        }
        for(int i=0;i<22+nb;i++)for(int j=0;j<i;j++){
            U q=g[i]&g[j];
            if(pop(q)>1)return;
            if(q&&(g[i]&b(j))&&!(inc[i]&inc[j]&inc[fst(q)])){
                if(i==20&&j<6)continue;
                if(i<6&&j==(i^1))continue;
                return;
            }
        }
        ++legal;
        // Only additional active perpendicularities matter. They
        // use vertices 7..19 and require an obtuse projection gap.

        for(int i=0;i<5;i++)group[i]&=b(20)-1;
        for(int i=7;i<20;i++)for(int j=7;j<i;j++)if(gap(pos[i],pos[j])>5&&admit(g,i,j)){
            opt[i][j]=opt[j][i]=em(m);a[m]=i;d[m]=j;all|=em(m++);
        }
        if(!select(0))return;
        ++trials;visit(all,0);
    }
};
struct Generator {
    int y,poor,dy;
    int code[20]{},known[20]{},tag[20]{};
    vector<F> binary,full;
    F rows[5];
    // At y's residue choose which of its three neighbours occurs.
    // Other vertices are determined by code or by the pair index.
    void assign(Check& c,int r,U mask){
        if(r==5){
            if(mask==b(20)-b(9)){Check a=c;a.run();}
            return;
        }
        int v=-1;
        U take=0;
        for(int p:rows[r]){
            int k=code[p];
            if(!k)return;
            if(k==21)k+=r;
            if(k==7)v=p;
            else take|=b(k);
        }
        if(v<0){
            c.group[r]=take;
            assign(c,r+1,mask|(take&(b(20)-1)));
        }else for(int i=7;i<=9;i++)if(known[i]==v){
            c.group[r]=take|b(i);
            assign(c,r+1,mask|(take&(b(20)-1))|(i==9?b(i):0));
        }
    }
    // List the nb bases through the other horizontal labels,
    // then the remaining full bases in increasing order.
    void build(int r,int first,U mask){
        if(r==5){
            if((mask&(b(20)-b(10)))!=(b(20)-b(10)))return;
            Check c{};
            for(int i=7;i<20;i++)c.pos[i]=known[i],c.tag[i]=tag[i];
            assign(c,0,0);return;
        }
        const auto& base=r<nb?binary:full;
        for(int i=first;i<(int)base.size();i++){
            U t=mask;
            for(int p:base[i])t|=b(code[p]);
            if(pop(t&(b(20)-b(10)))+3*(4-r)<10)continue;
            rows[r]=base[i];
            build(r+1,r<nb?0:i+1,t);
        }
    }
    void run(){
        // Residue zero is the line perpendicular to v. The y residue
        // and those of the three x pairs occupy ranks 1..4. Add five
        // per quarter turn. The poor pair uses just two positions.
        int h=0,m=10;
        for(int i=1;i<=4;i++)if(i!=y){
            for(int j=0;j<(h==poor?2:4);j++){
                known[m]=i+5*j;tag[m]=2*h+j%2;code[known[m]]=m;++m;
            }
            ++h;
        }
        assert(m==20);
        known[7]=known[9]=y+5*dy;
        known[8]=(known[7]+10)%20;
        code[known[7]]=code[known[8]]=7;
        tag[7]=tag[8]=tag[9]=6;
        code[0]=code[10]=21;
        // The directions of a base occupy consecutive quadrants,
        // in increasing residue order.
        for(int i=0;i<=4;i++)for(int j=i+1;j<=4;j++)for(int k=j+1;k<=4;k++)for(int r=0;r<4;r++){
            F row{i+5*r,j+5*((r+1)%4),k+5*((r+2)%4)};
            if(code[row[0]]&&code[row[1]]&&code[row[2]])(i?full:binary).push_back(row);
        }
        build(0,0,0);
    }
};
int main(){
    for(nb=2;nb<=3;nb++){
        bare=legal=trials=branch=sol=left=0;
        for(int y=1;y<=4;y++)for(int p=0;p<3;p++)for(int d=0;d<4;d++){
            Generator r{};r.y=y;r.poor=p;r.dy=d;
            r.run();
        }
        printf("k %d bare %lld legal %lld trials %lld branch %lld tests %lld left %lld\n",
               nb+3,bare,legal,trials,branch,sol,left);
        assert(!left);
    }
}
