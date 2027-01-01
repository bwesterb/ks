// 107d. A simultaneous change using exactly one erased neighbour.
// The output is a lower estimate in billionths on each eighth-degree bin.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>

using namespace std;
using I = long long;
using W = __int128;
constexpr int STEP=8, M=60*STEP;
constexpr I D=1<<19, S=1<<26;
I lo[M+1], hi[M+1], rect[M+2][M+2];

I root(I a) {
    I r=sqrt((double)a);
    while (r*r>a) --r;
    while ((r+1)*(r+1)<=a) ++r;
    return r;
}

int first(I top, I bot) {
    assert(top>=0 && bot>0);
    W t=(W(top)*S+bot-1)/bot;
    if (t>lo[M]) return M+1;
    return lower_bound(lo,lo+M+1,(I)t)-lo;
}

int last(I top, I bot) {
    assert(top>=0 && bot>0);
    W t=W(top)*S/bot;
    if (t>=hi[M]) return M;
    return int(upper_bound(hi,hi+M+1,(I)t)-hi)-1;
}

void sweep() {
    constexpr I n=2048, dp=D/n, dq=dp/4, dr=dp;
    I passed=0;
    for (I p=0; 100*(p+dp)<=45*D; p+=dp)
    for (I q=D-dq; 100*q>=95*D; q-=dq) {
        I P=p+dp, Q=q+dq;
        I X2=D*D+P*P+Q*Q;
        I x=root(D*D+p*p+q*q), X=root(X2)+1;
        for (I r=D-dr; 100*r>=70*D; r-=dr) {
            I R=r+dr;
            I s=q-(P*R+D-1)/D, U=Q-p*r/D;
            if (r<=U) continue;
            I k=p*D+q*r, K=P*D+Q*R;
            I t=r*D-P*U, T=R*D-p*s;
            I l=D*D+q*s, L=D*D+Q*U;
            assert(t>0 && l>T && K>0);
            if (k<=T) continue;

            // Bins a through A-1 guarantee the conflict erasing x.
            int a=max(first(X*R,l),first(X*(D-s),k-T));
            if (a>=M) continue;
            int A=last(x*(D+r),L-t);
            I num=(p+q)*s-D*D+r*D, den=(L+T)*D-(p+q)*k;
            if (num<=0) continue;
            if (den>0) A=min(A,last(x*num,den));
            if (a>=A) continue;

            // Bins b through B-1 guarantee the conflict erasing y.
            I Y2=D*D+R*R+U*U;
            I y=root(D*D+r*r+s*s), Y=root(Y2)+1;
            int b=first(Y*(D-p),l+k);
            int B=min(last(y*(q-P),L-t),last(y*D,K));
            num=q*(r+s)-D*D-P*D;
            den=(L-k)*D-(r+s)*t;
            if (num<=0) {
                if (den>=0) continue;
                b=max(b,first(-Y*num,-den));
            } else if (den>0) B=min(B,last(y*num,den));
            if (b>=B) continue;

            I weight=W(303963550)*D*D*D*D/(W(X2)*Y2);
            rect[a][b]+=weight; rect[A][b]-=weight;
            rect[a][B]-=weight; rect[A][B]+=weight;
            ++passed;
        }
    }
    cerr<<"Accepted boxes "<<passed<<"\n";
    for (int i=1; i<=M; ++i) for (int j=0; j<=M; ++j)
        rect[i][j]+=rect[i-1][j];
    I cells=n*n*n*4;
    for (int i=0; i<=M; ++i) {
        I sum=0;
        for (int j=0; j<=M; ++j) {
            sum+=rect[i][j];
            assert(sum>=0);
            cout<<sum/cells<<" ";
        }
        assert(!sum);
        cout<<"\n";
    }
}

int main() {
    for (int i=0; i<=M; i++) {
        assert(cin>>lo[i]>>hi[i]);
        assert(lo[i]<=hi[i] && (i==0 || lo[i]>hi[i-1]));
    }
    sweep();
}
