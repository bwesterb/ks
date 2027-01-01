// Midpoint integration and a concave majorant for the loss in 062d.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
using namespace std;
using I = long long;
using W = __int128;
constexpr I B=1<<23;            // coordinates, also units per degree
constexpr I A=1LL<<36;
constexpr I PI=215888603272;    // lower in units of A
constexpr I RHO=262489065822;   // upper on 12/pi in units of A
constexpr int STEP=16, M=90*STEP;
W mass[M+2], moment[M+2], total, error, rough;
I leaves;
int depth;

I root(I a){
    I r=sqrt((double)a);
    while(r*r>a) --r;
    while((r+1)*(r+1)<=a) ++r;
    return r;
}

I small_angle(W top,W bot){
    assert(top>=0 && 2*top<=bot);
    I t=A*top/bot;
    I sum=0,z=t;
    for(int i=1;i<=39;i+=2){
        sum+=((i&2)?-1:1)*(z/i);
        z=I(W(z)*t/A);
        z=I(W(z)*t/A);
    }
    return sum;
}

I angle(W top,W bot){
    assert(top>0 && bot>0);
    I a;
    if(2*top<=bot)a=small_angle(top,bot);
    else if(2*bot<=top)a=PI/2-small_angle(bot,top);
    else if(top<=bot)a=PI/4-small_angle(bot-top,bot+top);
    else a=PI/4+small_angle(top-bot,bot+top);
    return min<I>(90*B,(W(a+72)*180*B+PI-1)/PI);
}

I H(I p,I q){
    return p*p-(B+p)*(B-q);
}

void square(I x,I y,I h,int k){
    if(x>y || H(x+h,y+h)<=0)return;
    const I area=h*h/(1+(x==y));
    if(k==22){
        // Bound density by 4 and the arc fraction by 1/2.
        rough+=W(area)*2*A;
        return;
    }
    I p=x+h/2,q=y+h/2;
    // At the midpoint use the full arc or stop at the score threshold.
    bool full=H(q,p)>=0;
    W D=full ? W(p*(B-p)+q*(B-q)+p*q)*B
             : W(p)*B*(q-p)+W(p)*(B*B-p*(p+q))+W(B-q)*(q*(p+q)-B*B);
    W lower=D-W(full?2:5)*h*B*B;
    if(H(x,y)>0 && lower>0){
        // Use 1/L for a lower bound on D throughout the cell.
        int j=0;
        while((lower<<j)<W(B)*B*B)++j;
        if(k>=depth+(2*j+2)/3){
            assert(j<=18);
            I L=1LL<<j;
            I m=36+(full?38:75)*L+(full?22:66)*L*L;
            I X=B*B+p*p+q*q,r=root(X);
            W N=full ? W(p+q-B)*B*(r+1) : W(H(p,q))*(r+1);
            I a=angle(N,D);
            I b=(a*STEP+B-1)/B;
            W den=W(r)*X;
            W w=(W(RHO)*B*B*B+den-1)/den*area;
            total+=w;
            mass[b]+=w;
            moment[b]+=w*a;
            // Pure second derivatives suffice for the midpoint bound.
            W div=12*W(B)*B;
            error+=((W(m)*A*h*h+div-1)/div)*area;
            ++leaves;
            return;
        }
    }
    h/=2;
    square(x,y,h,k+1);
    square(x,y+h,h,k+1);
    square(x+h,y+h,h,k+1);
    if(x!=y)square(x+h,y,h,k+1);
}

int main(int argc,char** argv){
    assert(argc==2);
    depth=stoi(argv[1]);
    assert(depth>=9 && depth<=16);
    square(0,0,B,0);
    W scale=W(A)*B*B,unit=180*B;
    cerr<<leaves<<" cells. Error in trillionths "
        <<I(error*1000000000000LL/scale)<<" + "<<I(rough*1000000000000LL/scale)<<endl;
    W sum=0,rem=total;
    for(I i=0;i<=M;++i){
        sum+=moment[i];rem-=mass[i];
        W t=sum+rem*(i*B/STEP)+(error+rough)*unit;
        // Truncate only after rounding upwards.
        W v=(t>>44)+1;
        W d=(scale*unit)>>44;
        cout<<i<<" "<<I((v*1000000000000LL+d-1)/d)<<"\n";
    }
    assert(rem==0);
}
