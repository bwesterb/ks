// Four wings through a prescribed forced one in ten listed real bases.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
using std::array;
using std::vector;
using std::pair;
using std::min;
using std::max;
using Word=array<int,3>;
using Signature=array<int,6>;
constexpr int ANY=16;
constexpr int U=26;
constexpr int maxedges=135;
using Edges=std::bitset<maxedges>;
using Choices=std::bitset<729>;
Choices byslot[18];
using Mask=unsigned;
int first(Mask x) { return __builtin_ctz(x); }
int count(Mask x){return __builtin_popcount(x);}
constexpr Mask bit(int i){return Mask(1)<<i;}
constexpr int group(int x){return x%4;}
constexpr int partner(int x){return 2*group(x)+((x/4)%2);}
constexpr bool obtuse(int a,int b){
    int d=(b-a)&15;
    return d>4 && d<12;
}
constexpr bool incompatible(int a,int b){
    return a!=ANY && b!=ANY && group(a)==group(b) && partner(a)!=partner(b);
}
struct WordInfo {Word w;int n;};
vector<WordInfo> words;
int transform[32][81];

void make_words(){
    for(int a=0;a<=16;a++)for(int b=a;b<=16;b++)for(int c=b;c<=16;c++){
        auto possible=[](int x,int y){
            return y==16 || (obtuse(x,y)&&group(x)!=group(y));
        };
        if(!possible(a,b)||!possible(a,c)||!possible(b,c))continue;
        int n=(a!=16)+(b!=16)+(c!=16);
        words.push_back({{a,b,c},n});
    }
    assert(words.size()==81);
    for(int s=0;s<729;s++){
        int r=s;
        for(int p=0;p<6;p++){
            byslot[3*p+r%3].set(s);
            r/=3;
        }
    }
    std::sort(words.begin(),words.end(),[](auto a,auto b){
        return a.n==b.n ? a.w<b.w : a.n>b.n;
    });
    std::map<Word,int> idx;
    for(int j=0;j<81;j++)idx[words[j].w]=j;
    for(int t=0;t<32;t++)for(int i=0;i<81;i++){
        Word w=words[i].w;
        for(int& x:w)if(x!=ANY)x=(t+((t&16)?-x:x))&15;
        std::sort(w.begin(),w.end());
        transform[t][i]=idx.at(w);
    }
}

struct Stats {
    uint64_t raw=0,quoted=0,solve=0,nodes=0,tests=0,left=0;
    void print()const{
        printf("%llu %llu %llu %llu %llu %llu\n",
            (unsigned long long)raw,(unsigned long long)quoted,
            (unsigned long long)solve,
            (unsigned long long)nodes,(unsigned long long)tests,(unsigned long long)left);
        fflush(stdout);
    }
} stats;
int target=18;

struct Shape {
    Signature sig;
    int occ[8]{},mult[16]{},need[8]{},base[8]{},bad=0;

    // Reflection and cyclic relabelling of the sixteen projected directions.
    bool canonical()const{
        for(auto& row:transform){
            Signature v{};
            for(int i=0;i<6;i++)v[i]=row[sig[i]];
            std::sort(v.begin(),v.end());
            if(v<sig)return false;
        }
        return true;
    }
    int two(int v)const{return occ[v]==2?25:27;}
    int one(int v)const{return 17-2*occ[v];}
    int offset(int v)const{return target-occ[v]-occ[v^1];}
    bool admissible(){
        for(int d:occ)if(!d || d>3)return false;
        int single[8]{};
        bad=0;
        for(int i=0;i<4;i++){
            int variation=0;
            for(int j=i;j<16;j+=4)
                variation+=max(0,mult[j]-mult[(j+4)&15]);
            if(variation>2)return false;
            for(int j=i;j<i+8;j+=4)
                if(!mult[j] || !mult[j+8])
                    single[partner(j)]=mult[j]?j+1:j+9;
            if(single[2*i]||single[2*i+1])bad|=bit(i);
        }
        if(count(bad)>2)return false;
        if(count(bad)==2)for(int i=0;i<4;i++)
            if(single[2*i] && single[2*i+1])return false;
        for(int v=0;v<8;v++){
            int p=v/2;
            int pole=p+4*(1-v%2);
            int repairs=count(bad&~bit(p));
            if(repairs==1) {
                int i=first(bad&~bit(p));
                int a=single[2*i]-1,b=single[2*i+1]-1;
                if(a>=0 && b>=0 && obtuse(pole,a)!=obtuse(pole,b))repairs=2;
            }
            base[v]=repairs;
            int price=repairs>=2 ? two(v) : repairs==1 ? one(v) : 0;
            need[v]=price-offset(v);
            if(need[v]+(occ[v]+1)/2>15)return false;
        }
        return true;
    }
};

struct Angular {
    int a,b; // closed point if equal, otherwise open interval.
    bool possible(Angular v)const{
        for(int k=-2;k<=2;k++)
            if(v.b+16*k-a>4 && v.a+16*k-b<12)return true;
        return false;
    }
    int side(Angular v)const{
        int strict=(a==b && v.a==v.b);
        for(int k=-2;k<=2;k++) {
            int l=v.a+16*k-b,h=v.b+16*k-a;
            if(l>=strict && h<=8-strict)return 1;
            if(l>=8+strict && h<=16-strict)return -1;
        }
        return 0;
    }
    bool same(Angular v)const{
        if(a==b || v.a==v.b)return a==v.a && b==v.b;
        for(int k=-2;k<=2;k++)
            if(a<v.b+16*k && v.a+16*k<b)return true;
        return false;
    }
};

struct Trial {
    static cosine::Test test;
    Shape shape;
    int label[18];
    Angular angle[18];
    Mask g[27]{},same[27]{},positive[18]{},side[18][2]{};
    Edges possible,remove[maxedges],edge[18][18],at[18],active[8];
    vector<Edges> forced;
    Mask paired[8]{};
    unsigned char wing[18]{};
    int E=0,I[maxedges],J[maxedges];
    vector<Edges> rows;
    vector<pair<int,Choices>> backups[8];
    bool prepared=false;

    void join(int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
    void unlink(int i,int j){g[i]^=bit(j);g[j]^=bit(i);}
    void spans(){
        for(int k=0;k<6;k++){
            const auto& t=words[shape.sig[k]];
            int base=3*k;
            for(int j=0;j<3;j++){
                int a=t.w[j],i=base+j;
                label[i]=a;
                angle[i]={a,a};
                if(a!=ANY){
                    join(i,18+partner(a));
                    paired[partner(a)]|=bit(base)+bit(base+1)+bit(base+2);
                    wing[i]=1;
                }
                join(i,base+(j+1)%3);
            }
            if(t.n==2){
                int a=t.w[0],b=t.w[1];
                if(b-a>8){
                    std::swap(a,b);b+=16;
                }
                assert(b-a>4 && b-a<8);
                angle[base+2]={b+4,a+12};
            }else if(t.n==1){
                int a=t.w[0];
                angle[base+1]={a+4,a+8};
                angle[base+2]={a+8,a+12};
            }else if(t.n==0)for(int j=0;j<3;j++)angle[base+j]={0,32};
        }
        for(int i=18;i<26;i++){
            join(i,U);join(i,i^1);
        }
        for(int i=0;i<18;i++)for(int j=0;j<18;j++)if(i/3!=j/3 &&
                (label[i]==ANY)==(label[j]==ANY) && angle[i].same(angle[j]))
            same[i]|=bit(j);
    }

    void directions(){
        for(int a=0;a<18;a++)for(int b=0;b<18;b++){
            if(!angle[a].possible(angle[b]))positive[a]|=bit(b);
            int s=angle[a].side(angle[b]);
            if(s)side[a][s>0]|=bit(b);
        }
    }

    // For a path i-a-b-j the sign of i.j equals [i,b][a,j].
    // Also use k-i-a-b. Skip all comparisons without definite signs.
    bool directed(int a,int b)const{
        for(int s=0;s<2;s++)
            for(Mask r=g[a]&side[b][!s];r;r&=r-1){
                int i=first(r);
                if(g[b]&positive[i]&side[a][!s])return false;
                if(g[i]&positive[b]&side[a][s])return false;
            }
        return true;
    }

    // A formal square would force one pair of opposite rays to coincide.
    bool could_add(int a,int b)const{
        Mask sa=same[a]&~(7U<<(3*(b/3))), sb=same[b]&~(7U<<(3*(a/3)));
        for(Mask s=g[a]&~sb;s;s&=s-1)
            if(g[first(s)]&g[b]&~sa)return false;
        return directed(a,b)&&directed(b,a);
    }

    bool options(){
        int counts[8]{};
        for(int t=0;t<6;t++)for(int u=0;u<t;u++){
            int start=E;
            int usable=0;
            for(int i=3*t;i<3*t+3;i++)for(int j=3*u;j<3*u+3;j++){
                if(!angle[i].possible(angle[j]) || !could_add(i,j))continue;
                int mask=255;
                if(label[i]!=ANY)mask^=bit(partner(label[i]));
                if(label[j]!=ANY)mask&=~bit(partner(label[j]));
                usable|=mask;
                for(int v=0;v<8;v++)if(mask&bit(v))active[v].set(E);
                at[i].set(E);at[j].set(E);
                I[E]=i;J[E]=j;possible.set(E);
                edge[i][j].set(E);edge[j][i].set(E);
                E++;
            }
            for(int v=0;v<8;v++)counts[v]+=bool(usable&bit(v));
            for(int i=start;i<E;i++)for(int j=start;j<E;j++)remove[i].set(j);
        }
        for(int v=0;v<8;v++)if(counts[v]<shape.need[v])return false;
        for(int i=0;i<18;i++) {
            if(label[i]!=ANY)forced.push_back(at[i]);
            else {
                for(int v=0;v<8;v++)
                    if((at[i]&active[v])!=at[i])forced.push_back(at[i]&active[v]);
                forced.push_back(at[i]);
            }
        }
        for(auto& row:forced)if(row.none())return false;
        return true;
    }
    bool transversals(int t,Mask chosen,Edges hit){
        if(t==6){
            if(hit.none())return false;
            rows.push_back(hit);
            return true;
        }
        for(int i=3*t;i<3*t+3;i++){
            Edges add=hit;
            bool ok=true;
            for(Mask s=chosen;s;s&=s-1){
                int j=first(s);
                if(incompatible(label[i],label[j])){ok=false;break;}
                add|=edge[i][j];
            }
            if(ok && !transversals(t+1,chosen|bit(i),add))return false;
        }
        return true;
    }
    bool repairs(const Edges& chosen) const{
        for(int v=0;v<8;v++){
            auto actual=active[v]&chosen;
            int cost=actual.count()+shape.offset(v);
            int f=count(shape.bad&~bit(v/2));
            Mask low=0;
            for(Mask s=paired[v];s;s&=s-1){
                int i=first(s);
                if(label[i]!=ANY && partner(label[i])==v)continue;
                int degree=wing[i]+(actual&at[i]).count();
                if(!degree)return false;
                if(degree<2)low|=bit(i/3);
            }
            f=max(shape.base[v],f+count(low));
            if(f>2 || (f==2 && cost<shape.two(v)) ||
                       (f==1 && cost<shape.one(v)))return false;
        }
        return true;
    }
    void prepare(){
        prepared=true;
        Choices cls[16]{};
        for(int i=0;i<18;i++)if(label[i]!=ANY)cls[label[i]]|=byslot[i];
        for(int v=0;v<8;v++){
            int p=v/2,pole=p+4*(1-v%2);
            Choices activeSet;
            activeSet.set();
            for(int j=0;j<16;j++)if(partner(j)==v)activeSet&=~cls[j];
            auto add=[&](int i,int j,int k=-1){
                int f=2+(k!=-1);
                int codes[]={i,j,k},orient[4]={};
                Mask used=0,axes=0;
                for(int n=0;n<f;n++){
                    int a=codes[n];
                    int sign=obtuse(pole,a)?1:-1;
                    if(group(a)==p || (axes&bit(partner(a))) ||
                      orient[group(a)]==sign)return;
                    axes|=bit(partner(a));
                    orient[group(a)]=sign;
                    used|=bit(a);
                }
                Choices q[8]{},trial=activeSet;
                int cost=shape.two(v)-shape.offset(v);
                for(int h=0;h<16;h++)
                    if(used&bit(h))cost+=shape.mult[h];
                    else q[partner(h)]|=cls[h];
                for(int h=0;h<4;h++)if(h!=p)
                    trial&=~(q[2*h]&q[2*h+1]);
                if(f==3)cost=16;
                if(cost>0)backups[v].push_back({cost,trial});
            };
            for(int i=0;i<16;i++)for(int j=0;j<i;j++){
                add(i,j);
                for(int k=0;k<j;k++)add(i,j,k);
            }
        }
    }
    bool thinning(const Edges& chosen){
        if(!prepared)prepare();
        Choices live;
        live.set();
        for(int e=0;e<E;e++)if(chosen[e])
            live&=~(byslot[I[e]]&byslot[J[e]]);
        for(int v=0;v<8;v++){
            int actual=int((chosen&active[v]).count());
            for(const auto& [cost,trial]:backups[v])
                if(actual<cost && (live&trial).none())return false;
        }
        return true;
    }
    void visit(Edges free,Edges chosen,int placed=0){
        ++stats.nodes;
        Edges opts,one;
        int few=maxedges+1;
        for(auto& r:rows){
            Edges hit=r&chosen;
            if(hit.any()){
                if(hit.count()==1)one|=hit;
            }else{
                Edges a=r&free;
                if(a.none())return;
                if(int(a.count())<few){opts=a;few=a.count();}
            }
        }
        if(one!=chosen)return;
        if(!opts.any()) {
            for(auto& row:forced)if((row&chosen).none())return;
        }
        int need=0;
        for(int i=0;i<18;i++)need+=(at[i]&chosen).none();
        if(2*(15-placed)<need)return;
        for(auto& r:forced)if((r&chosen).none()){
            Edges a=r&free;
            if(a.none())return;
            if(int(a.count())<few){opts=a;few=a.count();}
        }
        for(int v=0;v<8;v++){
            if(shape.need[v]<=0)continue;
            int missing=shape.need[v]-int((chosen&active[v]).count());
            if(!opts.any() && missing>0)return;
            if(missing>min(int((free&active[v]).count()),15-placed))return;
        }
        if(!opts.any()){
            if(!repairs(chosen) || !thinning(chosen))return;
            ++stats.tests;
            if(test.refuted(27,g,1))return;
            ++stats.left;
            printf("left");
            for(auto x:shape.sig)printf(" %d",x);
            for(auto x:g)printf(" %u",x);
            printf("\n");fflush(stdout);
            return;
        }
        for(int e=0;e<E;e++)if(opts[e]){
            free.reset(e);
            int i=I[e],j=J[e];
            join(i,j);
            Edges rest=free&~remove[e];
            for(int f=0;f<E;f++)if(rest[f]&&!could_add(I[f],J[f]))rest.reset(f);
            visit(rest,chosen|edge[i][j],placed+1);
            unlink(i,j);
        }
    }
    void run(){
        spans();directions();
        if(!options() || !transversals(0,0,Edges{}))return;
        ++stats.solve;
        visit(possible,Edges{});
    }
};
cosine::Test Trial::test;

struct Generate {
    Shape s{};
    void visit(int p,int left,int start){
        if(p==6){
            assert(!left);++stats.raw;
            if(!s.admissible()||!s.canonical())return;
            ++stats.quoted;
            Trial trial{};trial.shape=s;trial.run();
            return;
        }
        for(int i=start;i<81;i++){
            int n=words[i].n;
            if((6-p)*n<left)break;
            if(n>left)continue;
            bool ok=true;
            for(int j:words[i].w)if(j!=ANY){
                if(s.occ[partner(j)]>=3 || s.mult[j]>=2)ok=false;
            }
            if(!ok)continue;
            s.sig[p]=i;
            for(int j:words[i].w)if(j!=ANY){
                ++s.occ[partner(j)]; ++s.mult[j];
            }
            visit(p+1,left-n,i+(n==3));
            for(int j:words[i].w)if(j!=ANY){
                --s.occ[partner(j)]; --s.mult[j];
            }
        }
    }
};

int main(){
    make_words();
    uint64_t checked=0;
    for(target=14;target<=18;++target){
        stats=Stats{};
        Generate{}.visit(0,target,0);
        printf("%d ",target);
        stats.print();
        checked+=stats.tests;
        if(stats.left)return 1;
    }
    assert(checked==15125);
}
