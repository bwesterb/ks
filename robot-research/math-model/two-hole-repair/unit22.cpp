// 107zzd. Unit weights on all 22 available rays.
#include "attach12.hpp"
namespace available22 {
void solveOne(const Graph& old,Mask free,int T);
int n,d,m,t,minD,maxD;
Graph g;
Mask all,covered,must,exclude,forbid[22];
struct Stats {
    long long H,sign,pre,full,list,ok,final;
};
Stats stats[3]; // covered degree three, uncovered degree three, degree four
long long inputs;
int kind;
constexpr int L=12;
using Bits=array<uint64_t,L>;
struct Part{
    Mask m,hood;
    int size,edge;
    Bits avoids;
};
int words,n6;
Bits omit[22];
vector<Part> paired,solo;
vector<const Part*> pool;
bool independent(Mask M,int k){
    if(!k)return true;
    while(popcount(M)>=k){
        int i=first(M);M&=M-1;
        if(independent(M&~g[i],k-1))return true;
    }
    return false;
}
void record(Mask M,Mask T,int k){
    if(!k){
        assert(n6<64*L);
        for(Mask a=T;a;a&=a-1)omit[first(a)][n6>>6]|=uint64_t(1)<<(n6&63);
        n6++;
        return;
    }
    while(popcount(M)>=k){
        int i=first(M);M&=M-1;
        record(M&~g[i],T|bit(i),k-1);
    }
}
void masks(Mask allowed,Mask M,Mask hood,int size,int edge, Bits hit){
    if(size>=minD-2){
        Part s{M,hood,size,edge,{}};
        for(int i=0;i<words;i++){
            s.avoids[i]=~hit[i];
            if(i==words-1&&(n6&63))s.avoids[i]&=(uint64_t(1)<<(n6&63))-1;
        }
        if(!edge&&size<=maxD-2)paired.push_back(s);
        if(size>=minD-1)solo.push_back(s);
    }
    if(size==maxD-1)return;
    while(allowed){
        int i=first(allowed);allowed&=allowed-1;
        Mask e=g[i]&M;
        if(e&&(edge||((e|bit(i))&covered)))continue;
        Bits add=hit;
        for(int j=0;j<words;j++)add[j]|=omit[i][j];
        masks(allowed&~forbid[i],M|bit(i),hood|g[i],size+1,edge+bool(e),add);
    }
}
bool avoids(const Part& p,const Part& q){
    if(p.m&q.m)return false;
    for(int i=0;i<words;i++)if(p.avoids[i]&q.avoids[i])return false;
    return true;
}
bool matched(const Graph& h,Mask C,int left){
    if(!left)return true;
    while(popcount(C)>=2*left){
        int i=first(C);C&=C-1;
        for(Mask v=h[i]&C;v;v&=v-1)
            if(matched(h,C^bit(first(v)),left-1))return true;
    }
    return false;
}
void finish(const Part& a,const Part& b,const Part& c,const Part* q){
    int z=kind!=1;
    int edges=m+d+z+a.size+b.size+c.size+(q?q->size:0);
    if(edges>48)return;
    int T=t+z+a.edge+b.edge+c.edge+(q?q->edge:0);
    if(T<4||T>6)return;
    ++stats[kind].full;
    auto h=g;
    int j=n;
    for(auto M:{a.m,b.m,c.m,q?q->m:0}){
        if(!M)continue;
        h[j]=bit(21)|M;h[21]|=bit(j);
        for(Mask k=M;k;k&=k-1)h[first(k)]|=bit(j);
        j++;
    }
    if(z){h[n]|=bit(n+1);h[n+1]|=bit(n);}
    assert(j==21);
    Mask free=0;
    for(int i=0;i<22;i++){
        bool in=false;
        for(Mask y=h[i];y;y&=y-1)if(h[i]&h[first(y)]){in=true;break;}
        if(!in)free|=bit(i);
    }
    assert(popcount(free)==22-3*T);
    auto cost=[&](int i){
        int sum=0;
        for(Mask m=h[i];m;m&=m-1)sum+=1<<(3*popcount(h[first(m)]));
        return sum;
    };
    int chosen=cost(21);
    for(int i=0;i<21;i++)if(popcount(h[i])==d){
        if(z && (free&bit(i)))continue;
        if(cost(i)<chosen)return;
    }
    if(!matched(h,free,13-2*T))return;
    ++stats[kind].list;
    if(!Linear().reduce(h,22))return;
    ++stats[kind].ok;
    solveOne(h,free,T);
}
void pairAfter(const Part& c,const Part* q){
    int T=t+1+c.edge+(q?q->edge:0);
    if(T<4||T>6)return;
    pool.clear();
    Mask left=must&~c.m&~(q?q->m:0);
    for(const Part& a:paired){
        if(!avoids(c,a))continue;
        if(q&&(!avoids(*q,a)||independent(all&~(c.m|q->m|a.m),5)))continue;
        for(auto z:pool){
            const auto& b=*z;
            if((left & ~(a.m|b.m)) || (a.m & (b.m|b.hood)))continue;
            if(a.size+b.size>9-d)continue;
            finish(a,b,c,q);
        }
        pool.push_back(&a);
    }
}
bool newFull(const Part& a){
    if(!a.edge)return true;
    if(a.size<3)return false;
    for(Mask v=a.m&a.hood;v;v&=v-1)if(popcount(g[first(v)])<3)return false;
    return true;
}
void uncovered(){
    if(t<1||t>6)return;
    Mask cover=must;
    for(Mask u=covered;u;u&=u-1){
        int d0=popcount(g[first(u)]);
        if(d0<3)return;
        if(d0==3)cover|=bit(first(u));
    }
    for(auto c=solo.begin();c!=solo.end();c++)if(newFull(*c)){
        pool.clear();
        for(auto a=solo.begin();a!=c;a++)if(newFull(*a)&&avoids(*c,*a)){
            Mask left=cover&~(c->m|a->m);
            for(auto b:pool){
                if((left&~b->m)||!avoids(*a,*b))continue;
                if(independent(all&~(a->m|b->m|c->m),5))continue;
                finish(*a,*b,*c,nullptr);
            }
            pool.push_back(&*a);
        }
    }
}
void solve(){
    covered=must=exclude=0;
    m=0;
    for(int i=0;i<n;++i){
        int a=popcount(g[i]);
        if(a<minD-1||a>maxD)return;
        if(a<minD)must|=bit(i);
        if(a==maxD)exclude|=bit(i);
        m+=a;
        int c=0;forbid[i]=0;
        for(Mask u=g[i];u;u&=u-1){
            auto b=g[first(u)];
            forbid[i]|=b;
            c+=bool(g[i]&b);
        }
        if(c>2)return;
        if(c)covered|=bit(i);
    }
    m/=2;t=popcount(covered)/3;
    if(!t||t>6||independent(all,7))return;
    kind=d==3?0:2;
    ++stats[kind].H;
    if(!Linear().reduce(g,n))return;
    ++stats[kind].sign;
    n6=0;
    for(int i=0;i<n;i++)omit[i]={};
    record(all,0,6);words=(n6+63)/64;
    paired.clear();solo.clear();
    masks(all&~exclude,0,0,0,0,{});
    if(d==3){
        if(t>=2&&t<=5)for(auto& c:solo)pairAfter(c,nullptr);
        kind=1;uncovered();
    }else{
        for(auto c=solo.begin();c!=solo.end();c++)
            for(auto q=solo.begin();q!=c;q++)
                if(avoids(*c,*q))pairAfter(*c,&*q);
    }
}

bool useful(const Graph& old,int unit){
    Mask together[22]={};
    int k[22];
    for(int i=0;i<22;i++)k[i]=popcount(old[i])-2;
    for(int j=0;j<5;j++){
        Mask group=::marked[j];
        for(Mask z=group;z;z&=z-1){
            int i=first(z);
            together[i]=group;
            k[i]+=1+(j!=unit);
            if(k[i]>5)return false;
        }
    }
    for(int i=0;i<22;i++)if(k[i]>=4){
        for(Mask u=old[i]&~together[i];u;u&=u-1){
            int j=first(u);
            if(k[i]+k[j]>8 && !(old[i]&old[j]))return false;
        }
    }
    return true;
}
int unitMark(const Pattern& p){
    int w[6]={};
    for(auto g:p.pair)for(;g;g&=g-1)++w[first(g)];
    for(int i:p.mark)++w[i];
    int unit=-1;
    for(int j=0;j<5;j++)if(w[p.mark[j]]==1){
        assert(unit==-1);unit=j;
    }
    return unit;
}
long long lists=0;
void matching(const Graph& old,Mask free,int pairs,int idx,Mask single=0){
    if(!pairs){
        for(Mask u=free|single;u;u&=u-1){
            ::marked[idx++]=bit(first(u));
            ::marked[idx++]=bit(first(u));
        }
        assert(idx==5);
        ++lists;
        static array<vector<Pattern>,6> by = [](){
            array<vector<Pattern>,6> tab;
            for(auto& p:patterns[22])tab[1+unitMark(p)].push_back(p);
            return tab;
        }();
        for(int unit=-1;unit<5;unit++)if(useful(old,unit))for(auto& p:by[1+unit]){
            auto &s=::stats[22][p.kind];
            ++s.roots;
            if(!shape(p)||!mandatory())continue;
            ++s.graphs;
            if(search(s,{},0)){
                ++s.unresolved;
                cout<<"bad "<<p.kind;
                for(int i=0;i<30;i++)cout<<" "<<::g[i];
                cout<<endl;
            }
        }
        return;
    }
    int x=first(free);Mask rest=free^bit(x);
    for(Mask u=old[x]&rest;u;u&=u-1){
        ::marked[idx]=bit(x)|bit(first(u));
        matching(old,rest^bit(first(u)),pairs-1,idx+1,single);
    }
    if(popcount(rest)>=2*pairs){
        matching(old,rest,pairs,idx,single|bit(x));
    }
}
void solveOne(const Graph& old,Mask free,int T){
    ::t=T;core=old;
    matching(old,free,13-2*T,0);
}
void check(){
    for(string s;cin>>s;){
        n=s[0]-63;assert(n==17||n==18);
        d=21-n;
        minD=d;maxD=d==4?5:7;
        g={};all=bit(n)-1;
        int k=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++,k++){
            if((s[1+k/6]-63)>>(5-k%6)&1){g[i]|=bit(j);g[j]|=bit(i);}
        }
        solve();
        ++inputs;
    }
    cerr<<"inputs "<<inputs<<" lists "<<lists<<"\n";
    for(auto s:stats)cerr<<s.H<<" "<<s.sign<<" "<<s.full<<" "<<s.list<<" "<<s.ok<<" "<<s.final<<"\n";
}

}

int main(){
    char key;
    h=22;n=30;
    while(cin>>key&&key=='P'){
        Pattern p;
        cin>>h>>p.a>>p.kind>>p.x>>p.y;
        for(auto& m:p.pair)cin>>m;
        for(auto& m:p.mark)cin>>m;
        assert(cin&&h==22);
        patterns[h].push_back(p);
    }
    assert(cin&&key=='H'&&patterns[22].size()==360);
    available22::check();
    for(int k=0;k<5;k++){
        auto &s=stats[22][k];
        if(s.roots)cerr<<22<<" "<<k<<" "<<s.roots<<" "<<s.graphs<<" "<<s.sign<<" "<<s.robust<<" "<<s.nodes<<" "<<s.interval<<" "<<s.unresolved<<endl;
    }
}
