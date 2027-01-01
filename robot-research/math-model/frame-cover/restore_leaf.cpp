// One-step restorations for 062d. Read certified tangent enclosures.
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

I root(I a){
    I r=sqrt((double)a);
    while(r*r>a) --r;
    while((r+1)*(r+1)<=a) ++r;
    return r;
}
int first(I top,I bot){
    assert(top>=0 && bot>0);
    I t=(W(top)*S+bot-1)/bot;
    return lower_bound(lo,lo+M+1,t)-lo;
}
int last(I top,I bot){
    assert(top>=0 && bot>0);
    I t=W(top)*S/bot;
    return int(upper_bound(hi,hi+M+1,t)-hi)-1;
}
void sweep(int n){
    assert(n>=16 && n<=4096 && D%n==0 && n%16==0);
    const I h=D/n;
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
            // Width to the right of y is under 10 degrees.
            if(W(D-u)*X*D*S>=W(q)*(D*D+u*D+v*l1)*lo[10*STEP])continue;
            I Y2=D*D+U*U+V*V,Y=1+root(Y2),y=root(D*D+u*u+v*v);
            I r=(D-P)*y, t=Q*(D-u)+V*(D+P);
            I high=last(r,t);
            if(high<=0)continue;
            I den=(u+v)*(q*u-P*V)+(p-Q+u-V)*D*D;
            if(den<=0)continue;
            // y loses to the neighbour of y at angle b if low <= 8b <= high.
            int low=first((P+Q-u-v)*Y*D,den);
            if(low>=high)continue;
            // This gap at x excludes any rival before y in its arc.
            int a=first((U-l0)*X*D,q*(D*D+u*l0+v*D));
            if(a>M)continue;
            // Density 3/(pi^2 q X2 Y2) in p,q,u. Round down.
            I val=W(303963550)*D*D*D*D*D/(W(Q)*X2*Y2);
            rect[a][low]+=val;
            rect[a][high]-=val;
            ++pass;
        }
    }
    cerr<<"boxes "<<pass<<endl;
    for(int i=1;i<=M;++i)
        for(int j=0;j<=M;++j)rect[i][j]+=rect[i-1][j];
    I cells=I(n)*n*n;
    for(int i=0;i<=M;++i){
        I total=0;
        for(int j=0;j<=M;++j){
            total+=rect[i][j];
            assert(total>=0);
            cout<<total/cells<<' ';
        }
        assert(!total);
        cout<<'\n';
    }
}
int main(int argc,char** argv){
    assert(argc==2);
    for(int i=0;i<=M;i++){
        assert(cin>>lo[i]>>hi[i]);
        assert(lo[i]<=hi[i] && (i==0 || lo[i]>hi[i-1]));
    }
    sweep(stoi(argv[1]));
}
