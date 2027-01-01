// 107e. Enclose two changes on an edge, and the original restoration.
// Based on erased_neighbour.cpp and ../frame-cover/restore_leaf.cpp.
// All output entries are lower bounds in billionths.
#include <algorithm>
#include <string>
#include <cassert>
#include <cmath>
#include <iostream>

using namespace std;
using I = long long;
using W = __int128;
constexpr int STEP=16, M=60*STEP, H=80*STEP;
constexpr I D=1<<19, S=1<<26;
I lo[H+1], hi[H+1], rect[16][M+2][M+2];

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

void output(int groups, I cells) {
    for (int t=0; t<groups; ++t) {
        auto &a=rect[t];
        for (int i=1; i<=M; ++i) for (int j=0; j<=M; ++j)
            a[i][j]+=a[i-1][j];
        for (int i=0; i<=M; ++i) {
            I sum=0;
            for (int j=0; j<=M; ++j) {
                sum+=a[i][j];
                assert(sum>=0);
                cout<<sum/cells<<" ";
            }
            assert(!sum);
            cout<<"\n";
        }
    }
}

template<bool small> void pair_changes() {
    constexpr I n=small ? 1024 : 2048, dp=D/n, dq=dp/4, dr=dp;
    I passed=0;
    for (I p=0; 100*(p+dp)<=60*D; p+=dp)
    for (I q=D-dq; 100*q>=91*D; q-=dq) {
        I P=p+dp, Q=q+dq;
        I X2=D*D+P*P+Q*Q;
        I x=root(D*D+p*p+q*q), X=root(X2)+1;
        for (I r=D-dr; 100*r>=50*D; r-=dr) {
            I R=r+dr;
            I s=q-(P*R+D-1)/D, U=Q-p*r/D;
            // The arc before y. For small p a different original label
            // cannot interfere. The full mesh always uses the wider arc.
            I xnum=(100*D-91*r)*X, xden=(91*D+100*r)*D+s*(91*q-100*P);
            if (small && 100*P<=22*D) {
                xnum=(D-r)*X;
                xden=(D+r)*D+s*(q-P);
            }
            if (W(xnum)*S>=W(lo[(small ? 19 : 20)*STEP])*xden) continue;
            if (!(r>U || R<s)) continue;
            I k=p*D+q*r, K=P*D+Q*R;
            I t=r*D-P*U, T=R*D-p*s;
            I l=D*D+q*s, L=D*D+Q*U;
            if (t<=0 || l<=T) continue;
            if (k<=T) continue;

            // Bins a through A-1 guarantee the conflict erasing x.
            int a=max(first(X*R,l),first(X*(D-s),k-T));
            // On the expanded domain require the first coordinate of
            // the eraser to be above 5(1-q)/2 after normalisation.
            if (100*P>45*D) {
                I num=2*D*R+5*(D-q)*U, den=2*D*l-5*(D-q)*K;
                if (den<=0) continue;
                a=max(a, first(X*num,den));
            }
            if (a>=M) continue;
            int A=last(x*(D+r),L-t);
            I num=(p+q)*s-D*D+r*D, den=(L+T)*D-(p+q)*k;
            if (num<=0) continue;
            if (den>0) A=min(A,last(x*num,den));
            if (a>=A) continue;

            // Bins b through B-1 guarantee the conflict erasing y.
            I Y2=D*D+R*R+U*U;
            I y=root(D*D+r*r+s*s), Y=root(Y2)+1;
            int b=(r>U ? first(Y*(D-p),l+k) : first(Y*(D-q),t+k));
            int B=min(last(y*(q-P),L-t),last(y*D,K));
            num=q*(r+s)-D*D-P*D;
            den=(L-k)*D-(r+s)*t;
            if (num<=0) {
                if (den>=0) continue;
                b=max(b,first(-Y*num,-den));
            } else if (den>0) B=min(B,last(y*num,den));
            if (b>=B) continue;

            I weight=W(303963550)*D*D*D*D/(W(X2)*Y2);
            auto add=[&](int j, int start) {
                // Even index for a short second gap. Odd for a long one.
                for (int i=2*j; i<=2*j+(r>U); ++i) {
                    rect[i][start][b]+=weight; rect[i][A][b]-=weight;
                    rect[i][start][B]-=weight; rect[i][A][B]+=weight;
                }
            };
            if constexpr (!small) {
                add(0,a);
            } else {
                // Reach the last possible neighbour changing to label 2
                // before the end of the gap after the first conflict.
                I Z=(60*D+99)/100;
                if (p>0) Z=min(Z,((100*D-91*q)*D+100*p-1)/(100*p));
                I num0=X*(R*D+U*Z), den0=l*D-K*Z;
                if (den0<=0) continue;
                W t0=(W(num0)*S+den0-1)/den0;
                if (t0>lo[H]) continue;
                int stop=lower_bound(lo,lo+H+1,I(t0))-lo;
                constexpr int gaps[]={10,12,14,15,16,17,18,19};
                for (int j=0; j<8; ++j) {
                    if (W(xnum)*S>=W(lo[gaps[j]*STEP])*xden) continue;
                    int start=max(a,stop-gaps[j]*STEP);
                    if (start<A) add(j,start);
                }
            }
            ++passed;
        }
    }
    cerr<<"Pair mesh "<<n<<" boxes past the arc checks "<<passed<<"\n";
    output(small ? 16 : 2, n*n*n*4);
}

template<bool small> void restorations() {
    constexpr I n=small ? 2048 : 4096, h=D/n;
    constexpr int width=small ? 8 : 10;
    long long pass=0;
    for(I p=6*D/16;p<14*D/16;p+=h)
    for(I q=max(p+h,11*D/16);q<D;q+=h){
        I P=p+h,Q=q+h;
        I X2=D*D+P*P+Q*Q;
        I X=1+root(X2);
        I l0=D*(D-Q)/P, L0=(D*(D-q)+p-1)/p;
        I l1=D*(D-P)/Q;
        for(I u=12*D/16;u<D;u+=h){
            I U=u+h;
            I v=(D*D-P*U)/Q,V=(D*D-p*u+q-1)/q;
            if(v<=0 || V>=u || p+q<=U+V || u<=L0) continue;
            // Width to the right of y is under the chosen cutoff.
            if(W(D-u)*X*D*S>=W(q)*(D*D+u*D+v*l1)*lo[width*STEP])continue;
            I Y2=D*D+U*U+V*V,Y=1+root(Y2),y=root(D*D+u*u+v*v);
            I r=(D-P)*y, t=Q*(D-u)+V*(D+P);
            I high=last(r,t);
            if(high<=0)continue;
            I den=(u+v)*(q*u-P*V)+(p-Q+u-V)*D*D;
            if(den<=0)continue;
            // y loses to the neighbour of y at angle b if low <= 16b <= high.
            int low=first((P+Q-u-v)*Y*D,den);
            if(low>=high)continue;
            // This gap at x excludes any rival before y in its arc.
            int a=first((U-l0)*X*D,q*(D*D+u*l0+v*D));
            if(a>M)continue;
            // Density 3/(pi^2 q X2 Y2) in p,q,u. Round down.
            I val=W(303963550)*D*D*D*D*D/(W(Q)*X2*Y2);
            for(int j=0; j<(small ? 4 : 1); ++j) {
                if (small && W(D-u)*X*D*S>=W(q)*(D*D+u*D+v*l1)*lo[(2*j+2)*STEP])
                    continue;
                rect[j][a][low]+=val;
                rect[j][a][high]-=val;
            }
            ++pass;
        }
    }
    cerr<<"Restoration mesh "<<n<<" accepted boxes "<<pass<<"\n";
    output(small ? 4 : 1, n*n*n);
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    assert(argc==2);
    for (int i=0; i<=H; i++) {
        assert(cin>>lo[i]>>hi[i]);
        assert(lo[i]<=hi[i] && (i==0 || lo[i]>hi[i-1]));
    }
    string task=argv[1];
    if (task=="pairs") pair_changes<false>();
    else if (task=="close") pair_changes<true>();
    else if (task=="leaf") restorations<false>();
    else if (task=="tiny") restorations<true>();
    else assert(false);
}
