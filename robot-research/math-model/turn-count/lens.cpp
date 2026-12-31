// Directed local checks for 057z. C++17 with __int128.
// Feed the output of lens_samples.py to this executable.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;
using Z=int64_t;
constexpr int N = 2048;
constexpr int L = 2*N;
constexpr Z Q = Z(1) << 27;
constexpr Z cap2=27735, capthree=32865;
constexpr Z cap=Q*cap2/1000000, cap3=Q*capthree/1000000;
constexpr Z mu=498;
constexpr Z co[5][5]={{},{1222},{5208,-35176},{-13699,91308,-100000},
                      {10293,-49100,5810,100000}};
constexpr Z num=21, den=10;

Z ml(Z a, Z b) { return a*b/Q; }
Z mh(Z a, Z b) { return (a*b+Q-1)/Q; }
Z dl(Z a, Z b) { return a*Q/b; }
Z dh(Z a, Z b) { return (a*Q+b-1)/b; }
Z sl(Z a) { return ml(a,a); }
Z sh(Z a) { return mh(a,a); }
Z fourth(Z a) { return sh(sh(min(Q,a))); }
Z pos(Z a) { return max(Z(0),a); }

struct Sample {
    Z s0, s1, c0, c1, t0, t1, x0, x1, L, f;
} p[L+1];

// Gap table. Positions and arc lengths are in angular pitch units.
// A gap (i,j) between consecutive marks has uncovered K length
// [min(L-H,j-r)-max(H,i+r)]_+ for one of the two radii r.
// Add the two slope changes in j and take two prefix sums.
int heights;
Z length_t;
int32_t gap[L+1][L+1];
int32_t initial[L+1];
Z empty_sum;
void make_gap_table() {
    cin>>heights>>length_t;
    assert(cin && heights==8192 && length_t>0 && length_t<130000000);
    for (int k=0;k<heights;++k) {
        int H,r,s;
        cin>>H>>r>>s;
        assert(cin && H>=0 && H<=N && 0<=r && r<=s && s<=N);
        empty_sum+=2*(L-2*H);
        for (int d : {r,s}) {
            for (int i=0;i<=L;++i) {
                initial[i]+=max(0,min(i-d,L-H)-H);
                int start=max(H,i+d)+d;
                int stop=L-H+d;
                if (start<stop && start<L) {
                    ++gap[i][start+1];
                    if (stop<L) --gap[i][stop+1];
                }
            }
        }
    }
    for (int i=0;i<=L;++i) {
        int slope=0, area=0;
        for (int j=0;j<=L;++j) {
            slope+=gap[i][j];
            area+=slope;
            gap[i][j]=area;
        }
    }
}
Z charge(int m,Z amount) {
    // All products after conversion to 128-bit are nonnegative.
    __int128 z=(__int128)Q*mu*85*(6-m)*amount*length_t;
    __int128 d=(__int128)8*N*heights*1000000000000000LL;
    return Z(z/d)+1;
}
Z mono(int a,int m) {
    return charge(m,initial[a+1]+initial[L-a]);
}

// Upper bound on M at a grid point. A coefficient can have either sign.
struct Powers {
    Z lo[5],hi[5];
    void make(int a) {
        lo[0]=hi[0]=Q;
        for (int i=1;i<=4;++i) {
            lo[i]=ml(lo[i-1],p[a].x0);
            hi[i]=mh(hi[i-1],p[a].x1);
        }
    }
} powers[N+1];
Z corner(const Powers& a,const Powers& b) {
    Z x=a.hi[1],y=b.hi[1];
    Z z=mu*(-77*Q+105*(x+y)+35*mh(x,y));
    for (int i=1;i<=4;++i) for (int j=0;j<i;++j) {
        Z c=co[i][j];
        auto& u=c>=0?a:b;
        auto& v=c>=0?b:a;
        z+=64*abs(c)*(mh(u.hi[i],v.hi[j])-ml(v.lo[i],u.lo[j]));
    }
    return z/64000000+1;
}

vector<int> excess[L], tab[L], single3[L], pairtab[L];
Z end_upper[L];

// For each dyadic width merge each 2x2 square by a max or min.
void levels(vector<int>* table,int factor,bool upper) {
    for (int w=2;w<=N;w*=2) {
        int n=factor*L/w;
        auto& v=table[w/2];
        auto& out=table[w];
        out.reserve(n*n/4);
        for (int i=0;i<n;i+=2) for (int j=0;j<n;j+=2) {
            int k=i*n+j;
            out.push_back(upper?max({v[k],v[k+1],v[k+n],v[k+n+1]})
                               :min({v[k],v[k+1],v[k+n],v[k+n+1]}));
        }
    }
}
// One triangle of 044 in the form of 057x section 3.
// a0,a1 bound the effective angle. t1 bounds the true mate angle.
// j0,j1 bound the opposite angle. top caps the triangle height.
Z unique_triangle(int a0, int a1, int t1, int j0, int j1, Z top) {
    Z delta=p[a0].t0-p[j1].t1;
    if (delta<=0 || p[j0].s0==0 || top<=0) return 0;
    Z h=min(top,dl(ml(delta,ml(p[a0].s0,p[j0].s0)),
                   p[j0].s1+mh(p[a0].s1,p[j0].c1)));
    Z den=p[j1].s1-ml(p[t1].c0,p[j1].c0);
    if (den>0) {
        Z v=pos(Q-p[t1].s1)+ml(p[j0].t0,p[t1].c0);
        h=min(h,dl(ml(v,p[j1].s0),den));
    }
    if (h==0) return 0;
    Z a=p[a1].t1,b=p[j1].t1;
    Z w=mh(p[a1].s1,p[j0].c1);
    Z z=min(a,b+mh(a-b,dh(w,w+p[j0].s0)));
    Z m=2*Q+1+(sh(h)-4*h+sh(a)+sh(b)+sh(z)+mh(a,b)+mh(a,z)+mh(b,z))/6;
    // sqrt(m) <= (m+9/4)/3, pi < 355/113.
    Z scale=(1420*mh(m,m+9*Q/4)+338)/339;
    return dl(ml(delta,h),scale);
}

struct Angle {
    Z l, h, cl, ch, x;
    Angle(int i, int w) :
        l(p[2*i].t0), h(p[2*(i+w)].t1),
        cl(p[i+w].c0), ch(p[i].c1), x(p[i].x1) {}
};

// Lower bound on the positive part of (D-J-2) times the fraction assigned to the first entry.
Z price2(Z l, Z h, int c, int cw, int d, int dw) {
    Angle t(c,cw), u(d,dw);
    if (h >= ml(t.l,u.l) || num*h >= den*Q) return 0;
    Z first = den*Q-num*h;
    Z shell = fourth(h)+mh(sh(pos(Q-sl(l))),Q+(t.x+u.x+1)/2);
    Z pl = ml(t.cl,u.cl), ph = mh(t.ch,u.ch);
    Z tl = ml(t.l,u.l), th = mh(t.h,u.h);
    auto lower = [&](Z a, Z b, Z v1, Z v2, Z v3, Z v4) {
        Z sum = shell;
        for (Z v : {v1,v2,v3,v4}) sum += fourth(mh(v,ph));
        Z denom = first+pos(den*Q-num*ml(a,pl))+pos(den*Q-num*ml(b,pl));
        return (pos(35*(3*Q-sum)/8-2*Q))*first/denom;
    };
    Z plus = lower(tl-h,pos(Q-mh(h,th)),th-l,pos(Q-ml(l,tl)),
                   u.h+mh(h,t.h),t.h+mh(h,u.h));
    Z minus = lower(pos(u.l-mh(h,t.h)),pos(t.l-mh(h,u.h)),
                    th+h,Q+mh(h,th),pos(u.h-ml(l,t.l)),pos(t.h-ml(l,u.l)));
    return min(plus,minus);
}

Z price(Z l, Z h, int c, int d, int w) {return price2(l,h,c,w,d,w);}

void initialized_singles() {
    Z B=8*3*mu;
    for (int i=1;i<=4;++i) for (int j=0;j<i;++j)
        B+=8*(i+j)*abs(co[i][j]);
    Z correction=(5*B+999999)/1000000;
    for (int i=0;i<=N;++i) powers[i].make(i);
    array<Z,N+1> old,next;
    for (int j=0;j<=N;++j) old[j]=corner(powers[0],powers[j]);
    excess[1].reserve(N*N);
    tab[1].reserve(N*N);
    single3[1].reserve(N*N);
    for (int a=0;a<N;++a) {
        for (int j=0;j<=N;++j) next[j]=corner(powers[a+1],powers[j]);
        Z best=-Q;
        for (int j=0;j<N;++j) {
            Z t=correction+max({old[j],old[j+1],next[j],next[j+1]});
            best=max(best,t);
            excess[1].push_back(t);
            Z value=p[a+1].L+t;
            for (int i : {a,L-1-a}) for (int k : {j,L-1-j})
                value-=unique_triangle(i,i+1,i+1,k,k+1,Q);
            tab[1].push_back(value+mono(a,2));
            single3[1].push_back(value+mono(a,3));
        }
        for (int j=0;j<N;++j) {
            int k=N*a+j;
            excess[1][k]=best-excess[1][k];
        }
        end_upper[a]=end_upper[L-1-a]=best;
        old=next;
    }
    levels(tab,1,true);
    levels(single3,1,true);
    levels(excess,1,false);
}

void initialized_pairs() {
    pairtab[1].reserve(L*L);
    for (int u=0;u<L;++u) for (int v=0;v<L;++v) {
        if (u+v>L) {pairtab[1].push_back(-Q);continue;}
        Z best=-Q;
        for (int i=u;i<=u+1;++i) for (int j=v;j<=v+1;++j)
            if (i+j<=L) best=max(best,p[i].f+p[j].f+p[L-i-j].f);
        Z delta=charge(3,initial[u+1]+initial[v+1]+gap[u][L-v]);
        Z z=best+4-Q/3+end_upper[u]+end_upper[v]+delta;
        pairtab[1].push_back(z);
    }
    levels(pairtab,2,true);
}

Z up_micro(Z z) { return z*1000000/Q+1; }
void quarters() {
    // At most ten marks. A box endpoint is at most one step
    // away from the true mark. Round to the grid in common order.
    array<Z,L+1> old,next,price;
    for (int i=0;i<=L;++i)
        price[i]=max(end_upper[max(0,i-1)],end_upper[min(L-1,i)]);
    for (int m=0;m<=6;++m) {
        Z best[11]={charge(m,empty_sum)};
        for (int k=1;k<=(m==6?10:m);++k) {
            best[k]=-Q;
            for (int i=0;i<=L;++i) {
                int hi=min(i+1,L);
                Z z=p[i].f+charge(m,initial[hi]);
                if (k>1) {
                    z=-Q;
                    for (int j=0;j<=i;++j)
                        z=max(z,old[j]+p[i-j].f+charge(m,gap[max(0,j-1)][hi]));
                }
                next[i]=z+price[i];
                best[k]=max(best[k],next[i]+p[L-i].f+
                           charge(m,initial[min(L-i+1,L)])-Q/3+2);
            }
            old=next;
        }
        for (int t=m;t<=(m==6?10:m);++t) {
            Z cost=Q*(cap2+(capthree-cap2)*(t-2)-1510*max(0,2-t))/1000000;
            Z worst=0;
            for (int i=0;i<=t/2;++i) {
                if ((t==2 || t==3) && i==1) continue;
                worst=max(worst,best[i]+best[t-i]);
            }
            cout<<"marks "<<t<<" give at most "<<up_micro(worst)
                <<" versus "<<up_micro(cost)<<endl;
            assert(worst<=cost);
        }
    }
}


Z side_nodes=0, triple_nodes=0;
int triple_width=N;
Z nodes = 0;
int width = N;
// Two marks in separate quarters. Both possible dot products are tested.
void check(int a, int b, int c, int d, int w) {
    if (a>b || (a==b && c>d)) return;
    ++nodes;
    width = min(width,w);
    int m = N/w;
    auto peak = [&](int i, int j) { return tab[w][(i/w)*m+j/w]; };
    Z need = 1000000*(peak(a,c)+peak(b,d)-cap);
    if (need <= 0) return;
    int k = b-a;
    if (need <= mu*price(p[a+b+2*w].c0,p[a+b].c1,c,d,w)
        && need <= mu*price(p[max(0,k-w)].s0,p[k+w].s1,c,d,w)) return;
    if (w == 1) {
        cerr << "unresolved " << a << ' ' << b << ' ' << c << ' ' << d
             << " need " << need << '\n';
        exit(1);
    }
    int z = w/2;
    for (int i=0;i<16;++i)
        check(a+z*(i&1),b+z*((i>>1)&1),c+z*((i>>2)&1),d+z*(i>>3),z);
}


struct Side {
    int u,w,c,a0,a1;
    Z s0,s1,top,best;
    Side(int u,int v,int t,int c,int w) : u(u), w(w), c(c) {
        a0=max(0,2*N-u-v-2*w);
        a1=2*N-u-v;
        int k=abs(u-t);
        s0=p[max(0,k-w)].s0;
        s1=p[k+w].s1;
        top=pos(Q-p[a0].c1);
        best=Q;
    }
    // Bound the loss from the raw end price. A lower bound over
    // this entire interval can also exclude a sibling from the minimum.
    void optimize(int b,int r) {
        ++side_nodes;
        int i=min(u,L-u-w);
        Z value=excess[r][(i/r)*(N/r)+b/r];
        if (value>=best) return;
        value+=mu*price2(s0,s1,c,w,b,r)/1000000;
        if (value>=best) return;
        for (int j : {b,2*N-b-r}) {
            value+=unique_triangle(u,u+w,u+w,j,j+r,top);
            value+=unique_triangle(a0,a1,2*N-u,j,j+r,Q);
        }
        if (value>=best) return;
        if (r<=w) {best=value; return;}
        optimize(b+r/2,r/2);
        if (value<best) optimize(b,r/2);
    }
};
void triple(int u,int v,int t,int c,int w) {
    if (u+v>=2*N) return;
    ++triple_nodes;
    triple_width=min(triple_width,w);
    int m=N/w;
    Z need=pairtab[w][(u/w)*2*m+v/w]+single3[w][(t/w)*m+c/w]-cap3;
    if (need<=0) return;
    Side a(u,v,t,c,w);
    a.optimize(0,N);
    if (a.best>=need) return;
    Side b(v,u,2*N-t-w,c,w);
    b.optimize(0,N);
    if (a.best+b.best>=need) return;
    if (w==1) {
        cerr<<"triple unresolved "<<u<<" "<<v<<" "<<t<<" "<<c<<" need "
            <<need<<" versus "<<a.best<<" "<<b.best<<" nodes "<<triple_nodes<<endl;
        exit(1);
    }
    int z=w/2;
    for (int i=0;i<16;++i)
        triple(u+z*(i&1),v+z*((i>>1)&1),t+z*((i>>2)&1),c+z*(i>>3),z);
}
void check_triple() {
    for (int a : {0,N}) for (int b : {0,N}) triple(a,b,0,0,N);
    cout<<"triple boxes "<<triple_nodes<<" side intervals "<<side_nodes
        <<" smallest width "<<triple_width<<'/'<<N<<endl;
}

int main() {
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    static_assert(8*(25*cap2+8*capthree)+mu*699 < 8000000);
    Z n,q;
    cin>>n>>q;
    if (!cin || n!=N || q!=Q) return 1;
    for (auto& x : p) {
        cin>>x.s0>>x.s1>>x.c0>>x.c1>>x.t0>>x.t1
            >>x.x0>>x.x1>>x.L>>x.f;
        if (!cin) return 1;
    }
    make_gap_table();
    initialized_singles();
    quarters();
    initialized_pairs();
    check(0,0,0,0,N);
    cout<<"boxes "<<nodes<<" smallest width "<<width<<'/'<<N<<endl;
    check_triple();
}
