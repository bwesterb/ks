// 062i. Lower bounds for changing to a missing label. All angles in degrees.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <string>
using namespace std;
using I = long long;
using W = __int128;
constexpr I B=1<<22;
constexpr I A=1LL<<36;
constexpr I PI=215888603272; // lower for pi in units of A
constexpr I STEP=256, M=90*STEP;
I slope[2*M+2], result[M+1];

I root(I a){
    I r=sqrt((double)a);
    while(r*r>a) --r;
    while((r+1)*(r+1)<=a) ++r;
    return r;
}

// The same bounds as in loss_arcs.cpp. The input after reduction is <= 1/2.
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

I angle(W top,W bot,bool upper){
    assert(top>0 && bot>0);
    I a;
    if(2*top<=bot)a=small_angle(top,bot);
    else if(2*bot<=top)a=PI/2-small_angle(bot,top);
    else if(top<=bot)a=PI/4-small_angle(bot-top,bot+top);
    else a=PI/4+small_angle(top-bot,bot+top);
    if(upper)return min<I>(M,(W(a+72)*180*STEP+PI-1)/PI);
    return max<I>(0,W(a-72)*180*STEP/(PI+1));
}

int main(int argc,char** argv){
    assert(argc==2 || argc==3);
    int d=stoi(argv[1]);
    assert(d==12);
    I dp=B>>d, dq=dp>>4;
    for(I p=dp;100*(p+dp)<=46*B;p+=dp)
    for(I q=B-dq;100*q>=97*B;q-=dq){
        if(p+q<=B || q*(p+q)<=B*B)continue;
        I P=p+dp, Q=q+dq;
        I R=root(B*B+P*P+Q*Q)+1;
        I r=root(B*B+p*p+q*q);
        // Initial point u0 <= a, erasing interval extends at least to U.
        I a=(B*(B-q)+p-1)/p;
        I U=min(B*B/(P+Q),(q*(p+q)-B*B)/(Q-p));
        if(U<=a)continue;
        I V=(B*B-p*U+q-1)/q;
        I start=angle((B+a)*R,B*(B-a+q-P),true);
        I len=angle(W(U-a)*r*B,W(Q)*(B*B+U*a+B*V),false);
        // 3819718/10^6 < 12/pi. Store a lower density in millionths.
        I rate=W(3819718)*B*B*B/(W(R)*R*R);
        assert(start<=M && len<=M && rate>0);
        slope[start]+=rate;
        slope[start+len]-=rate;
    }
    I s=0,sum=0;
    for(int i=0;i<=M;i++){
        result[i]=sum;
        s+=slope[i];
        sum+=s;
    }
    assert(s>=0);
    I low=1LL<<62;
    int pos=0;
    for(int i=0;i<=M/2;i++){
        I v=result[i]+result[M-i];
        if(v<low){low=v;pos=i;}
    }
    I div=180*STEP*(B/dp)*(B/dq);
    if(argc==3){
        // 107e needs the individual lower bounds at sixteenths of a degree.
        assert(string(argv[2])=="--table");
        for(int i=0;i<=M;i+=16)
            cout<<i<<" "<<I(W(result[i])*1000/div)<<'\n';
        return 0;
    }
    cout<<"least at "<<pos<<"/"<<STEP<<" degrees, billionths "<<I(W(low)*1000/div)<<endl;
    assert(low>=310*div);
}
