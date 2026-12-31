// 056bp26. Piecewise randomized old colouring and a uniform bound
// on the probability of conflict with one additional real basis.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <iostream>
#include <vector>
#include <map>
#include <cstdint>
#include <ctime>
#ifdef NDEBUG
#error Run with assertions
#endif
using namespace std;
using L=int64_t;
using I=__int128_t;
using M=uint64_t;
constexpr int C=24, P=16384;
constexpr int N=192;
constexpr int Q=10000000;
constexpr L U=1000000000000LL;
L ceilq(I a,I b){
    assert(a>=0 && b>0);
    return L((a+b-1)/b);
}
L root(I d){
    assert(d>=0);
    L lo=0,hi=L(1)<<50;
    assert(I(hi)*hi>d);
    while(hi-lo>1){
        L m=(lo+hi)/2;
        if(I(m)*m<=d)lo=m;
        else hi=m;
    }
    return lo;
}
// Upper mass in units 1/U, with the Taylor correction in the note.
L mass(int n,int u,int v){
    L d=n*n+u*u+v*v;
    L r=root(I(d)*100000000);
    return ceilq(I(2)*U*1000*n*10000,I(3141)*d*r)+ceilq(I(2)*U*1000,I(3141)*n*n*n*n);
}
struct Vec{L x[3]{};L operator[](int i)const{return x[i];} L& operator[](int i){return x[i];}};
Vec operator*(L a,const Vec& v){return {{a*v[0],a*v[1],a*v[2]}};}
Vec operator+(const Vec& a,const Vec& b){return {{a[0]+b[0],a[1]+b[1],a[2]+b[2]}};}
Vec cross(const Vec& a,const Vec& b){return {{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]}};}
L length(const Vec& a){return root(I(a[0])*a[0]+I(a[1])*a[1]+I(a[2])*a[2]);}
Vec normal(Vec v){
    L r=length(v);
    assert(r>=Q/2);
    for(auto& d:v.x)d=L(I(d)*Q/r);
    return v;
}
void read(Vec& p){
    for(auto& x:p.x)assert(cin>>x && abs(x)<=Q);
    assert(abs(length(p)-Q)<=2);
}
struct Basis{
    Vec p[3];
    M mask[3];
    int e[3]={2,2,2};
    void read(){
        for(auto& h:mask)assert(cin>>h && h<(M(1)<<C));
        for(auto& y:p)::read(y);
    }
    int winner(int axis,int u,int v)const{
        int arg=0;
        L best=-1;
        for(int i=0;i<3;i++){
            L w=abs(N*p[i][axis]+u*p[i][(axis+1)%3]+v*p[i][(axis+2)%3]);
            if(w>best){best=w;arg=i;}
        }
        return arg;
    }
};
vector<Basis> fixed_set;
vector<pair<int,int>> trials;
int tau;
L drop=0;
struct Cell{
    L mass;
    uint16_t prob[C+1]{};
    int sum(M m)const{
        int t=0;
        for(;m;m&=m-1)t+=prob[__builtin_ctzll(m)];
        return t;
    }
    // The certificate defines an arbitrary probability distribution.
    // Use the rounded trial frames here exactly as supplied.
    void assign(int axis,int u,int v){
        int score[C+1]{},total=0;
        mass=::mass(N,u,v);
        for(auto [i,w]:trials){
            auto& g=fixed_set[i];
            M h=g.mask[g.winner(axis,u,v)];
            for(;h;h&=h-1)score[__builtin_ctzll(h)]+=w;
            total+=w;
        }
        score[C]=total/5;
        int a=tau,k=0;
        for(int s:score){a+=s;++k;}
        while(true){
            int b=tau,l=0;
            for(int s:score)if(s*k<a){b+=s;++l;}
            if(k==l)break;
            a=b;k=l;
        }
        assert(k);
        int z=P;
        for(int j=0;j<=C;j++){
            prob[j]=max(L(0),L(a-k*score[j]))*P/(k*tau);
            z-=prob[j];
        }
        assert(z>=0&&z<=C);
        prob[C]+=z;
        assert(sum((M(1)<<C)-1)+prob[C]==P);
        drop+=mass*prob[C];
    }
};
Cell cells[3][N][N];
// Cumulative mass for a chosen subset of colours along each row.
struct Prefix{
    L a[3][N][N+1]{};
    void prepare(M h){
        for(int d=0;d<3;d++)for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            auto& c=cells[d][i][j];
            a[d][i][j+1]=a[d][i][j]+c.mass*c.sum(h);
        }
    }
};
map<M,Prefix> pref;
Prefix& prefix(M h){
    auto [i,added]=pref.try_emplace(h);
    if(added)i->second.prepare(h);
    return i->second;
}

// Test a region in one cube chart by intersecting halfspaces.
// Halfspace a*N + b*u + c*v >= 0 may meet a pixel only if
// a*N + b*u + c*v + |b| + |c| >= 0 at its centre.
struct Region{
    int count=0;
    Vec w[8];
    L error[8];
    void include(Vec p,L r){
        assert(count<8);w[count]=p;error[count++]=r;
    }
    L measure(M mask)const{
        auto& table=prefix(mask);
        L result=0;
        for(int d=0;d<3;d++){
            int u=(d+1)%3,v=(d+2)%3;
            L x[8],b[8],c[8];
            for(int t=0;t<count;t++){
                x[t]=(w[t][d]+2*error[t])*N+(w[t][u]+w[t][v])*(1-N)+abs(w[t][u])+abs(w[t][v]);
                b[t]=2*w[t][u];c[t]=2*w[t][v];
            }
            for(int i=0;i<N;i++){
                L lo=0,hi=N;
                for(int t=0;t<count&&lo<hi;t++){
                    L a=x[t]+i*b[t];
                    if(a<0){
                        if(c[t]<=0){hi=0;break;}
                        lo=max(lo,(c[t]-1-a)/c[t]);
                    }else if(c[t]<0)hi=min(hi,1+a/(-c[t]));
                }
                if(lo<hi)result+=table.a[d][i][hi]-table.a[d][i][lo];
            }
        }
        return result;
    }
};
L evaluate(const Basis& f,bool single=false){
    L s=0;
    for(int i=0;i<3;i++)if(f.mask[i])for(int sign:{-1,1}){
        Region region;
        Vec x=sign*f.p[i];
        if(!single){
            for(int j=0;j<3;j++)if(j!=i)for(int z:{-1,1})
                region.include(x+z*f.p[j],f.e[i]+f.e[j]);
        }else{
            assert(i==0);
            for(int j:{1,2})for(int z:{-1,1})
                region.include(10*x+(7*z)*f.p[j],10*f.e[i]+7*f.e[j]);
            for(int a:{-1,1})for(int b:{-1,1})
                region.include(2*x+a*f.p[1]+b*f.p[2],2*f.e[i]+f.e[1]+f.e[2]);
        }
        s+=region.measure(f.mask[i]);
    }
    return drop+5*s;
}
constexpr L limit=U*P/1000*711;
double show(L v){return double(v)/(P*U);}
struct Sweep{
    // 0 fixed slot, 1 one singleton support, 2 two singleton supports.
    int kind;
    explicit Sweep(int k):kind(k){}
    Vec fixed,y,z;
    M first=0,second=0;
    L worst=0;
    int passes=0,bad=0,deepest=0;
    // Replace slot h by the normal of slots i and j, carrying
    // the whole parameter interval through normalization.
    bool product(Basis& g,int h,int i,int j){
        Vec raw=cross(g.p[i],g.p[j]);
        L err=g.e[i]+g.e[j]+4;
        L lo=length(raw)/Q-err;
        if(lo<=0)return false;
        L e=ceilq(Q*err,lo)+4;
        if(e>Q/3)return false;
        g.p[h]=normal(raw);
        g.e[h]=int(e);
        return true;
    }
    // Check parameter interval [(t-1)/k,(t+1)/k].
    void check(int k,int t){
        Basis g;
        g.mask[0]=first;g.mask[1]=second;g.mask[2]=0;
        int e=12+int(ceilq(Q,k));
        g.p[0]=normal(k*y+t*z);
        g.e[0]=e;
        bool valid=true;
        if(kind==2){
            g.p[1]=fixed;
            valid=product(g,1,0,1)&&product(g,2,0,1);
        }else{
            g.p[1]=fixed;
            g.p[2]=normal(k*z+(-t)*y);
            g.e[2]=e;
            if(kind==0){
                swap(g.p[0],g.p[1]);swap(g.e[0],g.e[1]);
            }
        }
        L v=valid?evaluate(g,kind==1):limit;
        if(v<limit||k>=1024){
            worst=max(worst,v);bad+=v>=limit;++passes;
            deepest=max(deepest,k);
        }else{
            check(2*k,2*t-1);
            check(2*k,2*t+1);
        }
    }
    void run(M a,M b,Vec p,Vec e,Vec f){
        first=a;second=b;fixed=p;
        for(int flip=0;flip<2;flip++){
            y=e;z=f;
            for(int t=-15;t<=15;t+=2)check(16,t);
            swap(e,f);
        }
    }
    void show_result()const{
        printf("group %d %d %d %d %lld %.9f t=%.3f\n",kind,passes,deepest,bad,(long long)worst,show(worst),double(clock())/CLOCKS_PER_SEC);
        fflush(stdout);
    }
};
int verify_profile(int normal_count,int triple_count,int pole_count,int pair_count,int trial_count){
    int n;
    Vec old[21];
    assert(cin>>n&&n==21);
    for(auto& v:old)read(v);
    vector<Basis> hinges;
    for(int k:{normal_count,triple_count,pole_count}){
        assert(cin>>n&&n==k);
        for(int i=0;i<k;i++){
            Basis f;f.read();
            (k==pole_count?hinges:fixed_set).push_back(f);
        }
    }
    M targ[21];
    for(auto& h:targ)assert(cin>>h && h<(M(1)<<C));
    vector<pair<int,int>> pairs;
    assert(cin>>n&&n==pair_count);
    while(n--){
        int i,j;assert(cin>>i>>j && i>=0 && i<j && j<21);
        pairs.emplace_back(i,j);
    }
    assert(cin>>n>>tau && n==trial_count && tau==10000);
    int total=0;
    while(n--){
        int i,w;assert(cin>>i>>w && i>=0 && i<int(fixed_set.size()) && w>0 && w<=200000);
        total+=w;assert(total<1500000);
        trials.emplace_back(i,w);
    }
    for(int d=0;d<3;d++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)
        cells[d][i][j].assign(d,2*i+1-N,2*j+1-N);
    printf("drop %lld %.7f\n",(long long)drop,show(drop));
    L worst=0;
    int bad=0;
    for(int i=0;i<int(fixed_set.size());i++){
        L total=evaluate(fixed_set[i]);
        if(total>=limit){
            if(bad<10)printf("bad %d %.7f\n",i,show(total));
            ++bad;
        }
        worst=max(worst,total);
    }
    printf("fixed %lld %.9f bad %d t=%.3f masks %zu\n",(long long)worst,show(worst),bad,double(clock())/CLOCKS_PER_SEC,pref.size());
    Sweep hinge{0},single{1},both{2};
    for(auto g:hinges)
        hinge.run(g.mask[0],0,g.p[0],g.p[1],g.p[2]);
    hinge.show_result();
    auto mate=[&](int i,int j){return old[3*(i/3)+(i+j)%3];};
    for(int i=0;i<21;i++)
        single.run(targ[i],0,old[i],mate(i,1),mate(i,2));
    single.show_result();
    for(auto [i,j]:pairs){
        int saved=both.bad;
        both.run(targ[i],targ[j],old[j],mate(i,1),mate(i,2));
        if(both.bad>saved)printf("pair %d %d %d\n",i,j,both.bad-saved);
    }
    both.show_result();
    assert(!bad&&!hinge.bad&&!single.bad&&!both.bad);
    return 0;
}
#ifndef SEVEN_PLUS_FIVE_LIBRARY
int main(){return verify_profile(930,358,96,168,84);}
#endif
