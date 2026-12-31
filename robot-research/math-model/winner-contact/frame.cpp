// Upper bound on simultaneous winners via a random real frame.
constexpr int D=4096, N=1024, M=4096, S=4096, R=16384;
#include "grid.hpp"

i64 diff[W][W];
// A pair of possible wins covers a rectangle in the two contact
// angles. Add one to each bin it meets, allowing overcount.
inline void update(const List& u,const List& v,int l,int h,int a,int b,int){
    for(int k=0;k<u.count;k++){
        int i0=(l+u.arc[k].l*J)/bin, i1=(h+u.arc[k].h*J+bin-1)/bin;
        for(int t=0;t<v.count;t++){
            int j0=(a+v.arc[t].l*J)/bin, j1=(b+v.arc[t].h*J+bin-1)/bin;
            diff[i0][j0]++; diff[i0][j1]--;
            diff[i1][j0]--; diff[i1][j1]++;
        }
    }
}
i64 C[M][M];
inline i64 four(int i,int j){
    return C[i][j]+C[M-1-i][j]+C[i][M-1-j]+C[M-1-i][M-1-j];
}
void report(){
    for(int i=0;i<W;i++){
        i64 d=0;
        for(int j=0;j<W;j++){
            d+=diff[i][j];
            diff[i][j]=d+(i==0?0:diff[i-1][j]);
            assert(diff[i][j]>=0);
            C[i%M][j%M]+=diff[i][j];
        }
    }
    i64 den=i64(8)*D*S*N, mx=0;
    int a=-1,b=-1;
    for(int i=0;i<M/2;i++)for(int j=0;j<=i;j++){
        i64 v=four(i,j)+four(j,i);
        auto excess=[](int k)->wide {
            i64 c=high(sine(T-2*k*bin));
            i64 u=(c*c+Q-1)/Q;
            return max<i64>(0,100*u-15LL*Q);
        };
        wide u=excess(i),w=excess(j);
        wide L=wide(den)*29350-wide(v)*1000000;
        assert(L>=0);
        // price 12000 * (cos^2(2 angle) - 0.15)_+^2 per end
        assert(5*L*Q*Q>=6*den*(u*u+w*w));
        if(v>mx){mx=v;a=i;b=j;}
    }
    cout.precision(11);
    cout<<"eps "<<EPS<<" D "<<D<<" S "<<S<<" N "<<N<<" R "<<R<<" M "<<M<<endl;
    cout<<mx<<" / "<<den<<" = "<<double(mx)/den<<" at "<<a<<" "<<b
        <<" ("<<90.*a/M<<", "<<90.*b/M<<")"<<endl;
    assert(mx==4032782986LL && 34*mx<den);
}
int main(){
    init_sin();
    setup();
    sum_cells<false>(update);
    report();
}
