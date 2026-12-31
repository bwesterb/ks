// One base against two, with arbitrary angular separation.
constexpr int D=4096, N=1024, M=512, S=4096, R=16384;
#include "grid.hpp"

i64 any_y[W];
auto both=new i64[W][M+1][M+1]{};
// Disjoint half-open ranges of possible bins after reduction modulo M.
struct Seg {int a,b;};
struct Segments {
    Seg e[12];
    int n=0;
    void put(int a,int b){
        assert(0<=a && a<b && b<=M);
        for(int i=0;i<n;){
            if(a>e[i].b || b<e[i].a)i++;
            else {
                a=min(a,e[i].a);
                b=max(b,e[i].b);
                e[i]=e[--n];
                i=0;
            }
        }
        assert(n<12);
        e[n++]={a,b};
    }
    void add(int a,int b){
        if(b-a>=M){put(0,M);return;}
        if(a>=M){a-=M;b-=M;}
        if(b<=M)put(a,b);
        else {put(a,M);put(0,b-M);}
    }
};
inline void update(const List& u,const List& v,int l,int h,int a,int b,int){
    Segments g;
    for(int t=0;t<v.count;t++){
        int j0=(a+v.arc[t].l*J)/bin, j1=(b+v.arc[t].h*J+bin-1)/bin;
        g.add(j0,j1);
    }
    for(int k=0;k<u.count;k++){
        int i0=(l+u.arc[k].l*J)/bin, i1=(h+u.arc[k].h*J+bin-1)/bin;
        any_y[i0]++;any_y[i1]--;
        auto box=[&](int j0,int j1,int k0,int k1,int s){
            both[i0][j0][k0]+=s;both[i1][j0][k0]-=s;
            both[i0][j1][k0]-=s;both[i1][j1][k0]+=s;
            both[i0][j0][k1]-=s;both[i1][j0][k1]+=s;
            both[i0][j1][k1]+=s;both[i1][j1][k1]-=s;
        };
        // The two y bases use the same set of bins g. Add the
        // union by inclusion-exclusion, counting a joint event once.
        for(int j=0;j<g.n;j++){
            auto [l0,h0]=g.e[j];
            box(l0,h0,0,M,1);
            box(0,M,l0,h0,1);
            for(int t=0;t<g.n;t++)box(l0,h0,g.e[t].a,g.e[t].b,-1);
        }
    }
}
void report(){
    for(int i=0;i<2*M;i++){
        if(i)any_y[i]+=any_y[i-1];
        for(int j=0;j<M;j++)
            for(int k=1;k<M;k++)both[i][j][k]+=both[i][j][k-1];
        for(int j=1;j<M;j++)
            for(int k=0;k<M;k++)both[i][j][k]+=both[i][j-1][k];
        if(i)for(int j=0;j<M;j++)
            for(int k=0;k<M;k++)both[i][j][k]+=both[i-1][j][k];
    }
    auto cnt=[](int i,int j,int k)->i64 {return both[i][j][k]+both[M+i][j][k];};
    i64 m1=0,m2=0,den=i64(4)*D*S*N;
    int a=-1,b=-1,c=-1;
    for(int i=0;i<M/2;i++){
        m1=max(m1,2*(any_y[i]+any_y[i+M]+any_y[M-1-i]+any_y[2*M-1-i]));
        for(int j=0;j<M/2;j++)for(int k=0;k<M;k++){
            i64 v=cnt(i,j,k)+cnt(i,M-1-j,M-1-k)+cnt(M-1-i,j,k)+cnt(M-1-i,M-1-j,M-1-k);
            if(v>m2){m2=v;a=i;b=j;c=k;}
        }
    }
    assert(m1==3557362758LL && m2==2730335650LL);
    cout.precision(11);
    cout<<"eps "<<EPS<<" D "<<D<<" S "<<S<<" N "<<N<<" R "<<R<<" M "<<M<<endl;
    cout<<m1<<" / "<<den<<" = "<<double(m1)/den<<endl;
    cout<<m2<<" / "<<den<<" = "<<double(m2)/den<<" at "<<a<<" "<<b<<" "<<c<<endl;
}
int main(){
    init_sin();
    setup();
    sum_cells<true>(update);
    report();
}
