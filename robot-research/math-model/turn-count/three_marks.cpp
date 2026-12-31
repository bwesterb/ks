// Directed angular inequalities at two and three marks, 057x.
// Feed the executable the output of three_samples.py.
// A pitch index represents pi/(4*N) radians. Angle intervals use
// their lower index and width. A Z represents the value times Q.
// ml, mh, dl, dh are directed products and quotients on nonnegatives.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;
using Z = int64_t;
constexpr int N = 1024;
constexpr Z Q = Z(1) << 27;
constexpr Z cap = Q*27850/1000000;
constexpr Z mu=385;
constexpr Z p1=1450, p2=2090, p3=6240, p4=5690;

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
} p[2*N+1];


Z d_upper(Z x) {
    return p1*x+p2*sh(x)-p3*ml(sl(x),x)+p4*sh(sh(x));
}
Z d_lower(Z y) {
    return p1*y+p2*sl(y)-p3*mh(sh(y),y)+p4*sl(sl(y));
}
// M is increasing in x and decreasing in y.
Z transfer(int a, int c, int w) {
    Z x=p[a].x1, y=p[c+w].x0;
    Z v=(-77*Q+105*(x+y)+35*mh(x,y));
    return 1+(mu*v+64*(d_upper(x)-d_lower(y)))/64000000;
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

Z local(int a, int c) {
    Z ans = p[a+1].L + transfer(a,c,1);
    for (int i : {a,2*N-1-a}) for (int j : {c,2*N-1-c})
        ans -= unique_triangle(i,i+1,i+1,j,j+1,Q);
    return ans;
}

struct Angle {
    Z l, h, cl, ch, x;
    Angle(int i, int w) :
        l(p[2*i].t0), h(p[2*(i+w)].t1),
        cl(p[i+w].c0), ch(p[i].c1), x(p[i].x1) {}
};

// Lower bound on (D-J) times the fraction assigned to the first entry.
Z price2(Z l, Z h, int c, int cw, int d, int dw) {
    Angle t(c,cw), u(d,dw);
    if (h >= ml(t.l,u.l) || 11*h >= 5*Q) return 0;
    Z first = 5*Q-11*h;
    Z shell = fourth(h)+mh(sh(pos(Q-sl(l))),Q+(t.x+u.x+1)/2);
    Z pl = ml(t.cl,u.cl), ph = mh(t.ch,u.ch);
    Z tl = ml(t.l,u.l), th = mh(t.h,u.h);
    auto lower = [&](Z a, Z b, Z v1, Z v2, Z v3, Z v4) {
        Z sum = shell;
        for (Z v : {v1,v2,v3,v4}) sum += fourth(mh(v,ph));
        Z den = first+pos(5*Q-11*ml(a,pl))+pos(5*Q-11*ml(b,pl));
        return (35*pos(3*Q-sum)/8)*first/den;
    };
    Z plus = lower(tl-h,pos(Q-mh(h,th)),th-l,pos(Q-ml(l,tl)),
                   u.h+mh(h,t.h),t.h+mh(h,u.h));
    Z minus = lower(pos(u.l-mh(h,t.h)),pos(t.l-mh(h,u.h)),
                    th+h,Q+mh(h,th),pos(u.h-ml(l,t.l)),pos(t.h-ml(l,u.l)));
    return min(plus,minus);
}

Z price(Z l, Z h, int c, int d, int w) {return price2(l,h,c,w,d,w);}

vector<Z> tab[2*N];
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


// Directed outwards for three marks in two quarters.
// The two marks in the same quarter have boundary gaps u,v,
// with separation a=q-u-v. From the singleton t and opposite
// angle c optimize each of the other opposite angles independently.
vector<Z> pairtab[2*N];
Z side_nodes=0, triple_nodes=0;
int triple_width=N;
constexpr Z cap3 = Q*32950/1000000;

Z raw_pair(int u,int v) {
    if (u+v>2*N) return -Q;
    auto end=[](int i) {
        Z x=p[i].x1;
        return 1+(mu*(-77*Q+105*x)+64*d_upper(x))/64000000;
    };
    return p[u].f+p[v].f+p[2*N-u-v].f-Q/3+end(u)+end(v);
}

void prepare_pairs() {
    vector<Z> point((2*N+1)*(2*N+1));
    for (int i=0;i<=2*N;++i) for (int j=0;j<=2*N;++j)
        point[i*(2*N+1)+j]=raw_pair(i,j);
    for (int i=0;i<2*N;++i) for (int j=0;j<2*N;++j) {
        int k=i*(2*N+1)+j;
        Z v=max({point[k],point[k+1],point[k+2*N+1],point[k+2*N+2]});
        pairtab[1].push_back(v+90);
    }
    for (int w=2;w<=N;w*=2) {
        int n=4*N/w;
        auto& v=pairtab[w/2];
        for (int i=0;i<n;i+=2) for (int j=0;j<n;j+=2) {
            int k=i*n+j;
            pairtab[w].push_back(max({v[k],v[k+1],v[k+n],v[k+n+1]}));
        }
    }
}

struct Side {
    int u,w,c,a0,a1;
    Z s0,s1,x,top,best;
    Side(int u,int v,int t,int c,int w) : u(u), w(w), c(c) {
        a0=max(0,2*N-u-v-2*w);
        a1=2*N-u-v;
        int k=abs(u-t);
        s0=p[max(0,k-w)].s0;
        s1=p[k+w].s1;
        x=max(p[u].x1,p[u+w].x1);
        top=pos(Q-p[a0].c1);
        best=Q;
    }
    // Bound the loss from the raw end price. A lower bound over
    // this entire interval can also exclude a sibling from the minimum.
    void optimize(int b,int r) {
        ++side_nodes;
        Z y=p[b+r].x0;
        Z value=pos((64*d_lower(y)-mu*mh(105*Q+35*x,y))/64000000);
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
    Z need=pairtab[w][(u/w)*2*m+v/w]+tab[w][(t/w)*m+c/w]-cap3;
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
    prepare_pairs();
    for (int a : {0,N}) for (int b : {0,N}) triple(a,b,0,0,N);
    cout<<"triple boxes "<<triple_nodes<<" side intervals "<<side_nodes
        <<" smallest width "<<triple_width<<'/'<<N<<endl;
}

int main() {
    Z n,q;
    cin >> n >> q;
    if (!cin || n != N || q != Q) return 1;
    for (auto &x : p) {
        cin >> x.s0 >> x.s1 >> x.c0 >> x.c1 >> x.t0 >> x.t1
            >> x.x0 >> x.x1 >> x.L >> x.f;
        if (!cin) return 1;
    }
    for (int a=0;a<N;++a) for (int c=0;c<N;++c)
        tab[1].push_back(local(a,c));
    for (int w=2;w<=N;w*=2) {
        int n = 2*N/w;
        auto &v = tab[w/2];
        for (int i=0;i<n;i+=2) for (int j=0;j<n;j+=2) {
            int k = i*n+j;
            tab[w].push_back(max({v[k],v[k+1],v[k+n],v[k+n+1]}));
        }
    }
    check_triple();
    check(0,0,0,0,N);
    cout << "boxes " << nodes << " smallest width " << width << '/' << N << '\n';
}
