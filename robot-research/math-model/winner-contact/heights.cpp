// One base against three. Partition cells by upper height and
// cap each subtotal by the probability of just the first win.
constexpr int D=1024, N=256, M=128, S=1024, R=4096;
#include "grid.hpp"

constexpr int Kmax=D/8;
i64 diff[Kmax][W][W],all_y[Kmax][W];
// A pair of possible wins covers a rectangle in the two contact
// angles. Add one to each bin it meets, allowing overcount.
inline void update(const List& u,const List& v,int l,int h,int a,int b,int y){
    int layer=(y-D/2)/4;
    assert(layer>=0 && layer<Kmax);
    for(int k=0;k<u.count;k++){
        int i0=(l+u.arc[k].l*J)/bin, i1=(h+u.arc[k].h*J+bin-1)/bin;
        all_y[layer][i0]++;all_y[layer][i1]--;
        for(int t=0;t<v.count;t++){
            int j0=(a+v.arc[t].l*J)/bin, j1=(b+v.arc[t].h*J+bin-1)/bin;
            diff[layer][i0][j0]++; diff[layer][i0][j1]--;
            diff[layer][i1][j0]--; diff[layer][i1][j1]++;
        }
    }
}
i64 C[M][M];
inline i64 four(int i,int j){
    return C[i][j]+C[M-1-i][j]+C[i][M-1-j]+C[M-1-i][M-1-j];
}

void report(){
    i64 totals[7][M/2]={};
    for(int q=0;q<Kmax;q++){
        for(auto& row:C)fill_n(row,M,0);
        auto& table=diff[q];
        auto& y=all_y[q];
        for(int i=0;i<W;i++){
            if(i)y[i]+=y[i-1];
            i64 d=0;
            for(int j=0;j<W;j++){
                d+=table[i][j];
                table[i][j]=d+(i==0?0:table[i-1][j]);
                assert(table[i][j]>=0);
                C[i%M][j%M]+=table[i][j];
            }
        }
        for(int i=0;i<M/2;i++){
            i64 best=0;
            for(int j=0;j<M/2;j++)best=max(best,four(i,j));
            i64 cap=2*(y[i]+y[M-1-i]+y[i+M]+y[2*M-1-i]);
            for(int k=1;k<=6;k++)
                totals[k][i]+=min(cap,k*best);
            totals[0][i]+=cap;
        }
    }
    i64 den=i64(4)*D*S*N;
    cout.precision(11);
    for(int k:{0,3}){
        i64 n=*max_element(totals[k],totals[k]+M/2);
        if(k==0)assert(n==56951968);
        if(k==3)assert(n==53020460);
        cout<<k<<" "<<n<<" / "<<den<<" = "<<double(n)/den<<endl;
    }
}
int main(){
    init_sin();
    setup();
    sum_cells<true>(update);
    report();
}
