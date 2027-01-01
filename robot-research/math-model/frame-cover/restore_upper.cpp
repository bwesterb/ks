// 062i. Outer sums for two entries of the original restricted restoration table.
#include <cassert>
#include <cmath>
#include <iostream>
using I = long long;
using W = __int128;
constexpr I D=1<<19, S=1<<26;

I root(I a){
    I r=std::sqrt((double)a);
    while(r*r>a) --r;
    while((r+1)*(r+1)<=a) ++r;
    return r;
}

int main(){
    I t10,lo[2],hi[2];
    assert(std::cin>>t10>>lo[0]>>hi[0]>>lo[1]>>hi[1]);
    constexpr I n=1024, h=D/n;
    I total[2]{};
    for(I p=6*D/16;p<14*D/16;p+=h)
    for(I q=std::max(p,11*D/16);q<D;q+=h){
        I P=p+h,Q=q+h;
        I X2=D*D+p*p+q*q, X=root(X2);
        I L0=(D*(D-q)+p-1)/p, L1=(D*(D-p)+q-1)/q;
        for(I u=12*D/16;u<D;u+=h){
            I U=u+h;
            I v=(D*D-P*U)/Q,V=(D*D-p*u+q-1)/q;
            if(v>=U || P+Q<=u+v)continue;
            if(W(D-U)*X*D*S>W(Q)*(D*D+U*D+V*L1)*t10)continue;
            if(W(u-L0)*X*D>W(Q)*(D*D+U*L0+V*D))continue;
            I Y2=D*D+u*u+v*v;
            I y=root(Y2),Y=1+root(D*D+U*U+V*V);
            I den=(U+V)*(Q*U-p*v)+(P-q+U-v)*D*D;
            // qu-pv > 0 on the target region since q>p and u>v.
            if(den<=0)continue;
            I val=W(303963551)*D*D*D*D*D/(W(q)*X2*Y2)+1;
            for(int j=0;j<2;j++){
                if(W(p+q-U-V)*y*D*S>W(den)*hi[j])continue;
                if(W(D-p)*Y*S<W(q*(D-U)+v*(D+p))*lo[j])continue;
                total[j]+=val;
            }
        }
    }
    for(int j=0;j<2;j++){
        I upper=total[j]/(n*n*n)+1;
        std::cout<<"billionths at most "<<upper<<std::endl;
        assert(upper<=(j==0?367408:325230));
    }
}
