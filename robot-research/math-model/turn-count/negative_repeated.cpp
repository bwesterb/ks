#define KS_NO_MAIN
#include "negative.cpp"
// 057zb. r distinct marks, k doubled.
Z mprice(int i) {
    Z x=p[i].x1;
    return (mu*(-209*Q+770*x)-128*400*x)/128000000+1;
}
Z maximum[11][6];
void calc() {
    array<array<Z,L+1>,6> old,next;
    for (int r=1;r<=10;++r) {
        for (auto& v:next) v.fill(-Q);
        for (int k=0;k<=min(r,10-r);++k) {
            for (int i=0;i<=L;++i) {
                for (int d=0;d<=1;++d) {
                    if (k<d || k-d>r-1) continue;
                    Z z=p[i].f;
                    if (r>1) {
                        z=-Q;
                        for (int j=0;j<=i;++j) z=max(z,old[k-d][j]+p[i-j].f);
                    }
                    Z v=d?2*max(mprice(max(0,i-1)),mprice(min(L,i+1))):
                        max(end_upper[max(0,i-1)],end_upper[min(L-1,i)]);
                    if (d) v=max(v,2*mprice(i));
                    next[k][i]=max(next[k][i],z+v);
                    maximum[r][k]=max(maximum[r][k],z+v+p[L-i].f-Q/3+2);
                }
            }
        }
        old=next;
    }
    for (int r=1;r<=9;++r) for (int k=1;k<=min(r,10-r);++k) {
        Z best=0;
        for (int i=0;i<=r;++i) for (int j=0;j<=k;++j)
            if (i>=j && r-i>=k-j)
                best=max(best,maximum[i][j]+maximum[r-i][k-j]);
        Z drop=cap2+(capthree-cap2)*(r+k-2)-up_micro(best);
        cout<<r<<" "<<k<<" "<<up_micro(best)<<" "<<drop/k<<endl;
        assert(drop>=5270*k);
    }
}
int main() {
#ifdef NDEBUG
    return 1;
#endif
    int m,s; cin>>m>>s;
    assert(m==N && s==Q);
    for(auto& x:p)cin>>x.s0>>x.s1>>x.c0>>x.c1>>x.t0>>x.t1>>x.x0>>x.x1>>x.L>>x.f;
    assert(cin);
    initialized_singles();
    calc();
}
