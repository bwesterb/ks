// Upper bound on simultaneous winners via a random real frame.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using i64 = int64_t;
using wide = __int128;

constexpr int D=4096, N=1024, M=4096, S=4096, R=16384;
constexpr int EPS=81; // in thousandths
constexpr int T=1<<20, Q=1<<23; // quarter turn and unit length
constexpr int turn = T*4, tick=turn/N, bin=T/M, J=T/R;
constexpr int radius=tick;
constexpr int tmin=7*D/16, tmax=15*D/16;
static_assert(EPS>=0 && EPS<=90 && Q%D==0 && D%16==0 && T%S==0 && T%M==0 && T%R==0
              && turn%N==0 && tick%16==0 && N%2==0 && R<=32768);
#ifdef NDEBUG
#error Run the verifier with assertions enabled
#endif
struct Interval {int lo,hi;};
int sn[turn];
// Taylor at a fixed-point approximation. Allow two Q-units
// in either direction when looking up a value.
void init_sin(){
    constexpr i64 H=i64(1)<<56;
    constexpr i64 pi=wide(3141592653589793)*H/1000000000000000;
    for(int i=0;i<=T;i++){
        i64 x=wide(pi)*i/(2*T);
        i64 f=x, y=x;
        for(int j=2;j<=26;j+=2){
            f=wide(f)*x/(H*j);
            f=wide(f)*x/(H*(j+1));
            y+=(j&2)?-f:f;
        }
        int z=y/(H/Q);
        assert(z>=0 && z<=Q);
        sn[i]=sn[2*T-i]=z;
        sn[2*T+i]=sn[(turn-i)&(turn-1)]=-z;
    }
}
inline int sine(int a){return sn[a&(turn-1)];}
inline int low(int r){return max(0,r-2);}
inline int high(int r){return min(Q,r+2);}
inline int times_lo(int a,int b){return i64(a)*b/Q;}
inline int times_hi(int a,int b){return (i64(a)*b+Q-1)/Q;}
inline int maxcos(int l,int h){
    if((h&(turn-1))<=h-l) return Q;
    return high(max(sine(l+T),sine(h+T)));
}
inline int mincos(int l,int h){return -maxcos(l+2*T,h+2*T);}
// Enclose atan2(a,b) on the first quadrant. The floating
// estimate just selects a starting point for the two searches.
Interval direction(int alo,int ahi,int blo,int bhi){
    assert(alo>=0 && blo>=0 && ahi>=alo && bhi>=blo && (alo+blo>0));
    int q=clamp(int(atan2(double(alo+ahi),double(blo+bhi))*0.63661977236758*T),0,T);
    int l=q,h=q;
    while(l>0 && i64(high(sine(l)))*bhi>i64(low(sine(T-l)))*alo) l--;
    while(h<T && i64(low(sine(h)))*blo<i64(high(sine(T-h)))*ahi) h++;
    return {l,h};
}
inline Interval phase(int x,int a){
    int c=sine(T-a),s=sine(a);
    return direction(low(s),high(s),times_lo(x,low(c)),times_hi(x,high(c)));
}
inline Interval length_at(int i){
    i64 x=i*(Q/D), y=i64(Q)*Q-x*x;
    int a=sqrt(double(y));
    assert(i64(a)*a<=y && i64(a+1)*(a+1)>y);
    return {a,a+1};
}
struct Mate {int lo,hi,phase_lo,phase_hi;};
Mate mate[R+1];
struct Arc {uint16_t l,h;};
struct List {
    int count=0;
    Arc arc[6];
    void add(int l,int h){
        if(count && arc[count-1].h==l) arc[count-1].h=h;
        else {
            assert(count<6);
            arc[count++]={uint16_t(l),uint16_t(h)};
        }
    }
};
List winners[tmax-tmin+1][N];
// Possible wins at a fixed upper height, phase centre +/- radius.
// Store a union of intervals in the mate angle relative to the pole.
struct Anchor{
    int center;
    i64 lo,hi;
    // -1 rules out a win, +1 guarantees this comparison weakly,
    // 0 is undecided. The second mate uses reflected angles.
    inline int test(int l,int h,bool flip) const {
        int p=flip?-center:center;
        int a=p-radius+mate[l].phase_lo, b=p+radius+mate[h].phase_hi;
        if(i64(mate[h].lo)*1000+i64(EPS)*mincos(a,b)>hi) return -1;
        if(i64(mate[l].hi)*1000+i64(EPS)*maxcos(a,b)<=lo) return 1;
        return 0;
    }
    void refine(List& w,int l,int h) const {
        int a=test(l,h,false);
        if(a<0)return;
        int b=test(R-h,R-l,true);
        if(b<0)return;
        if((a && b)|| h-l<=1){w.add(l,h);return;}
        int mid=(l+h)/2;
        refine(w,l,mid); refine(w,mid,h);
    }
};
void setup(){
    for(int i=tmin;i<=tmax;i++){
        Interval len=length_at(i);
        int x=i*(Q/D);
        for(int k=0;k<=R;k++){
            Interval v=phase(x,k*J);
            int c=sine(T-k*J);
            mate[k]={times_lo(len.lo,low(c)),times_hi(len.hi,high(c)),6*v.lo,6*v.hi};
        }
        for(int j=0;j<N;j++){
            int p=j*tick;
            Anchor a{p,i64(x)*1000+i64(EPS)*mincos(p-radius,p+radius),
                       i64(x)*1000+i64(EPS)*maxcos(p-radius,p+radius)};
            a.refine(winners[i-tmin][j],0,R);
        }
    }
}

constexpr int W=2*M+1;
i64 diff[W][W];
// A pair of possible wins covers a rectangle in the two contact
// angles. Add one to each bin it meets, allowing overcount.
inline void update(const List& u,const List& v,int l,int h,int a,int b){
    for(int k=0;k<u.count;k++){
        int i0=(l+u.arc[k].l*J)/bin, i1=(h+u.arc[k].h*J+bin-1)/bin;
        for(int t=0;t<v.count;t++){
            int j0=(a+v.arc[t].l*J)/bin, j1=(b+v.arc[t].h*J+bin-1)/bin;
            diff[i0][j0]++; diff[i0][j1]--;
            diff[i1][j0]--; diff[i1][j1]++;
        }
    }
}
void sum_cells(){
    int maxerr=0;
    for(int i=tmin;i<tmax;i++){
        int x0=i*(Q/D),x1=(i+1)*(Q/D);
        int L=length_at(i+1).lo,H=length_at(i).hi;
        const List* row=winners[i+1-tmin];
        for(int f=0;f<S;f++){
            int l=f*(T/S),h=l+T/S;
            int y=(times_hi(H,high(sine(T-l)))+Q/D-1)/(Q/D);
            if(y<tmin) break;
            assert(y<=tmax);
            Interval delta=direction(times_lo(L,low(sine(l))),times_hi(H,high(sine(h))),x0,x1);
            int a=6*phase(x1,l).lo,b=6*phase(x0,h).hi;
            // Spin bin j at the x end matches K-j at the y end.
            // Offset both sets of centres by half the phase mismatch.
            int K=(a+b+tick)/(2*tick);
            int err=max(b-K*tick,K*tick-a);
            maxerr=max(maxerr,err);
            if(tick+err>2*radius){
                cerr<<i<<" "<<f<<" "<<double(err)/tick<<endl;abort();
            }
            const List* col=winners[y-tmin];
            for(int j=0;j<N;j++){
                if(!row[j].count)continue;
                const List& v=col[(K-j)&(N-1)];
                if(v.count)update(row[j],v,l,h,delta.lo,delta.hi);
            }
        }
    }
    cout<<"phase error "<<maxerr<<" / "<<tick<<endl;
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
    sum_cells();
    report();
}
