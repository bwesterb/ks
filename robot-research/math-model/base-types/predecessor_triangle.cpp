// Three two-base predecessor sets at twelve geometric bases.
// C++17 with the standard library only. Use predecessor_triangle.py to supply the forms.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Mask=unsigned;
using F=std::bitset<256>;
using Graph=std::array<Mask,30>;
int first(Mask s){return __builtin_ctz(s);}
int count(Mask s){return __builtin_popcount(s);}
constexpr Mask bit(int i){return Mask(1)<<i;}
constexpr Mask T=7;
bool target(int i){return i<3;}
struct Trial {
    Graph g{},bare{};
    static constexpr int order=29,n=23;
    Mask R;
    F edge[24][24]{},incident[24]{},require[24]{};
    int m[30]{},k[30]{},I[256],J[256],length=0;
    Mask b[12]{},t[30]{};
    Mask mandatory=0;
    F near[24][25]{};
    std::vector<std::pair<int,int>> symmetry;
    std::vector<F> rows;
    long long visits=0,tests=0;
    // A higher equivalent slot must attain a larger outside neighbour.
    // Branch on the pending requirement before rejecting any candidate.
    bool canonical(F& free,F& opt,int& few)const{
        for(auto [h,l]:symmetry){
            Mask z=g[l]&~bare[l];
            if(!z)continue;
            int p=32-__builtin_clz(z);
            if((g[h]&~bare[h])>>p)continue;
            F avail=(incident[h]&free)&~near[h][p];
            if(avail.none())return false;
            if(int(avail.count())<few){few=avail.count();opt=avail;}
        }
        return true;
    }
    void join(int i,int j){g[i]|=bit(j);g[j]|=bit(i);k[i]+=m[j];k[j]+=m[i];}
    void unlink(int i,int j){g[i]^=bit(j);g[j]^=bit(i);k[i]-=m[j];k[j]-=m[i];}
    // All bases are already present. Do not create triangles or squares.
    bool allowed(int i,int j)const{
        if(k[i]+m[j]+m[i]>7 || k[j]+m[i]+m[j]>7 ||
           k[i]+m[j]+k[j]+m[i]>8)return false;
        if(g[i]&g[j])return false;
        for(Mask s=g[i];s;s&=s-1)if(g[first(s)]&g[j])return false;
        if(target(i)&&((g[j]&T)||m[j]!=1))return false;
        if(target(j)&&((g[i]&T)||m[i]!=1))return false;
        if(target(i)&&target(j))return false;
        return true;
    }
    void add_edge(int a,int d){
        if(g[a]&bit(d) || !allowed(a,d))return;
        assert(length<256);
        I[length]=a;J[length]=d;
        incident[a].set(length);incident[d].set(length);
        edge[a][d].set(length);edge[d][a].set(length);
        if(!target(d))require[a].set(length);
        if(!target(a))require[d].set(length);
        length++;
    }
    // Independent transversals using at most one of vertices 0,1,2.
    bool trials(int i,Mask selected,Mask hit,F row){
        while(i<9 && (hit&bit(i)))++i;
        if(i==9){
            if(row.none())return false;
            rows.push_back(row);return true;
        }
        for(Mask s=b[i];s;s&=s-1){
            int a=first(s);
            if((g[a]&selected) || (target(a)&&(selected&T)))continue;
            F q=row;
            for(Mask r=selected;r;r&=r-1)q|=edge[a][first(r)];
            if(!trials(i+1,selected|bit(a),hit|t[a],q))return false;
        }
        return true;
    }
    void visit(F free,F chosen){
        ++visits;
        F opt,one;
        int few=257;
        if(!canonical(free,opt,few))return;
        for(Mask s=mandatory;s;s&=s-1){
            int i=first(s);
            if((chosen&require[i]).any())continue;
            F avail=require[i]&free;
            if(avail.none())return;
            if(int(avail.count())<few){few=avail.count();opt=avail;}
        }
        for(const F& row:rows){
            F hit=chosen&row;
            if(hit.any()){
                if(hit.count()==1)one|=hit;
            }else{
                F avail=row&free;
                if(avail.none())return;
                if(few>1 && int(avail.count())<few){few=avail.count();opt=avail;}
            }
        }
        // Minimality concerns only the genuine transversal rows.
        if(one!=chosen)return;
        if(opt.none()){
            ++tests;
            return;
        }
        for(int e=0;e<length;e++)if(opt[e]){
            int a=I[e],d=J[e];
            free.reset(e);
            join(a,d);
            bool ok=true;
            for(int h:{a,d})for(Mask s=(g[h]&~bare[h])&R;s;s&=s-1)
                if(k[h]+k[first(s)]>8)ok=false;
            if(ok){
                F pass=free;
                for(int f=0;f<length;f++)if(free[f])
                    if(!allowed(I[f],J[f]))pass.reset(f);
                visit(pass,chosen|edge[a][d]);
            }
            unlink(a,d);
        }
    }
    void run(){
        R=bit(n)-1;
        for(int j=0;j<12;j++){
            int x,y,z;
            if(scanf("%d%d%d",&x,&y,&z)!=3)abort();
            b[j]=bit(x)|bit(y)|bit(z);
            for(int h:{x,y,z}){
                t[h]|=bit(j);
                g[h]|=b[j]^bit(h);
            }
        }
        for(int i=0;i<order;i++){
            m[i]=count(t[i]);
            assert(m[i] && m[i]<=3 && bool(t[i]&511)==(i<n));
        }
        for(int i=0;i<order;i++)
            for(Mask s=g[i];s;s&=s-1)k[i]+=m[first(s)]-1;
        for(int i=0;i<3;i++){
            join(order-6+2*i,(i+1)%3);join(order-5+2*i,(i+2)%3);
        }
        bare=g;
        for(int i=0;i<n;i++){
            for(int j=0;j<i;j++)add_edge(i,j);
            // Bits 0 to 8 refer to the residual bases.
            for(Mask s=t[i]&511;s;s&=s-1) {
                bool ok=false;
                for(Mask r=(g[i]&R)&~b[first(s)]&~T;r;r&=r-1)
                    if(count(t[first(r)]&511)>1)ok=true;
                if(!ok)mandatory|=bit(i);
            }
        }
        for(int e=0;e<length;e++)for(int j=0;j<=n;j++){
            if(I[e]<j)near[J[e]][j].set(e);
            if(J[e]<j)near[I[e]][j].set(e);
        }
        for(int h=3;h<n;h++)for(int l=3;l<h;l++)
            if(m[h]==1 && t[h]==t[l])symmetry.emplace_back(h,l);
        for(int i=0;i<3;i++)if(count(t[i]&511)==2){
            Mask q=g[i]&R;
            assert(count(q)==4);
            int x=first(q);
            assert(q==(15u<<x));
            symmetry.emplace_back(x+3,x+1);
        }
        if(!trials(0,0,0,F{}))return;
        F all;
        for(int e=0;e<length;e++)all.set(e);
        visit(all,F{});
    }
};
int main(){
    int idx;
    for(;;){
        Trial trial;
        if(scanf("%d",&idx)!=1)break;
        trial.run();
        printf("%d %lld %lld\n",idx,trial.visits,trial.tests);fflush(stdout);
    }
}
