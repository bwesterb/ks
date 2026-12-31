// Local price checks for 057zc. Feed the output of two_quarters.py.
// Reuse the dyadic tables, triangle estimates and turn geometry of 057za.
#define KS_NO_MAIN
#include "negative.cpp"

namespace tuned {
Z mu, gamma, co[5][5], cap, cap3, grid_upper[L+1];
// Raw bounds, excluding the opposite-quarter cases at m=2 and m=3.
constexpr Z raw[][11]={
    {1,14647,19898,24630,39796,44528,49259,53890,58522,63153,67785},
    {1,14655,19965,24767,39930,44732,49534,54248,58961,63675,68388}
};
int grid_moment;
vector<int> phi[L];

// Strict upper integer square root.
int root(Z x) {
    Z a=0;
    for (Z bit=1<<27;bit;bit>>=1)
        if ((a+bit)*(a+bit)<=x) a+=bit;
    return a+1;
}

void moments(){
    int M;cin>>M;
    assert(M==1024);
    grid_moment=L/M;
    vector<array<Z,8>> U(M+1);
    for(auto& row:U)for(auto& x:row) {
        cin>>x;assert(cin&&abs(x)<30000000);
    }
    // Two quarters. Shifting by pi/2 negates modes 2 and 6.
    // Include 12000 units of 10^-9 before changing to micro-units.
    vector<int> last,now(M+1);
    for (auto& a:U) {
        int j=0;
        for (auto& b:U) {
            Z z=0;
            for(int i=1;i<8;i++){
                Z x=a[i]+((i==2||i==3||i==6||i==7)?-b[i]:b[i]);
                z+=x*x;
            }
            now[j++]=(a[0]+b[0]+root(z)+12000+999)/1000;
        }
        if(!last.empty())for(int k=0;k<M;k++)
            phi[grid_moment].push_back(max({last[k],last[k+1],now[k],now[k+1]}));
        last=now;
    }
    for(int w=2*grid_moment;w<L;w*=2){
        int n=2*L/w;
        auto& a=phi[w/2];
        for(int i=0;i<n;i+=2)for(int j=0;j<n;j+=2){
            int k=n*i+j;
            phi[w].push_back(max({a[k],a[k+1],a[k+n],a[k+n+1]}));
        }
    }
}
// gamma in millionths. The result shares the scale of mu*price.
Z gain(int a,int b,int w){
    int z=max(w,grid_moment);
    Z value=phi[z][(a/z)*(L/z)+b/z];
    return gamma*(value-31100)*Q/1000000+1;
}
Z end_price(const Powers& a,const Powers& b) {
    Z x=a.hi[1],y=b.hi[1];
    Z z=mu*(176*Q-385*ml(Q-x,Q-y));
    for (int i=1;i<=4;++i) for (int j=0;j<i;++j) {
        Z c=co[i][j];
        auto& u=c>=0?a:b;
        auto& v=c>=0?b:a;
        z+=128*abs(c)*(mh(u.hi[i],v.hi[j])-ml(v.lo[i],u.lo[j]));
    }
    return z/128000000+1;
}

void initialized_singles() {
    Z B=8*4*mu;
    for (int i=1;i<=4;++i) for (int j=0;j<i;++j)
        B+=8*(i+j)*abs(co[i][j]);
    Z correction=(5*B+999999)/1000000;
    for (int i=0;i<=N;++i) powers[i].make(i);
    array<Z,N+1> old,next;
    for (int j=0;j<=N;++j) old[j]=end_price(powers[0],powers[j]);
    excess[1].reserve(N*N);
    tab[1].reserve(N*N);
    for (int a=0;a<N;++a) {
        for (int j=0;j<=N;++j) next[j]=end_price(powers[a+1],powers[j]);
        Z best=-Q;
        for (int j=0;j<N;++j) {
            Z t=correction+max({old[j],old[j+1],next[j],next[j+1]});
            best=max(best,t);
            excess[1].push_back(t);
            Z value=p[a+1].L+t;
            for (int i : {a,L-1-a}) for (int k : {j,L-1-j})
                value-=unique_triangle(i,i+1,i+1,k,k+1,Q);
            tab[1].push_back(value);
        }
        for (int j=0;j<N;++j) {
            int k=N*a+j;
            excess[1][k]=best-excess[1][k];
        }
        end_upper[a]=end_upper[L-1-a]=best;
        old=next;
    }
    for (int i=0;i<=N;i++) {
        Z best=-Q;
        for(int j=0;j<=N;j++)best=max(best,end_price(powers[i],powers[j]));
        grid_upper[i]=grid_upper[L-i]=best+correction;
    }
    levels(tab,1,true);
    levels(excess,1,false);
}

void initialized_pairs() {
    pairtab[1].reserve(L*L);
    for (int u=0;u<L;++u) for (int v=0;v<L;++v) {
        if (u+v>L) {pairtab[1].push_back(-Q);continue;}
        Z best=-Q;
        for (int i=u;i<=u+1;++i) for (int j=v;j<=v+1;++j)
            if (i+j<=L) best=max(best,p[i].f+p[j].f+p[L-i-j].f);
        Z z=best+4-Q/3+end_upper[u]+end_upper[v];
        pairtab[1].push_back(z);
    }
    levels(pairtab,2,true);
}

Z up_micro(Z z) { return z*1000000/Q+1; }
void quarters(int id) {
    // Round all marks in a quarter by one uniform variate.
    // The grid price already includes the interpolation correction.
    // Two units per mark and two per quarter cover the gap sums.
    array<Z,L+1> old,next,price;
    for (int i=0;i<=L;++i)
        price[i]=grid_upper[i]+2;
    Z best[11]={0};
    for (int k=1;k<=10;++k) {
        best[k]=-Q;
        for (int i=0;i<=L;++i) {
            Z z=p[i].f;
            if (k>1) {
                z=-Q;
                for (int j=0;j<=i;++j) z=max(z,old[j]+p[i-j].f);
            }
            next[i]=z+price[i];
            best[k]=max(best[k],next[i]+p[L-i].f-Q/3+2);
        }
        old=next;
    }
    for (int t=0;t<=10;++t) {
        Z limit=raw[id-1][t];
        Z worst=0;
        for (int i=0;i<=t/2;++i) {
            if ((t==2 || t==3) && i==1) continue;
            worst=max(worst,best[i]+best[t-i]);
        }
        cout<<"marks "<<t<<" give at most "<<up_micro(worst)
            <<" versus "<<limit<<endl;
        assert(up_micro(worst)<=limit);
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
    // Even the separate quarter caps give Phi-31100 <= 1586.
    if (need <= -gamma*1800*Q/1000000) return;
    int k = b-a;
    if (need+gain(a,L-b-w,w) <= mu*price(p[a+b+2*w].c0,p[a+b].c1,c,d,w)
        && need+gain(a,b,w) <= mu*price(p[max(0,k-w)].s0,p[k+w].s1,c,d,w)) return;
    if (w == 1) {
        cerr << "unresolved " << a << ' ' << b << ' ' << c << ' ' << d
             << " need " << need << " gains " << gain(a,L-b-w,w) << " " << gain(a,b,w) << '\n';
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
    for (int a : {0,N}) for (int b : {0,N}) triple(a,b,0,0,N);
    cout<<"triple boxes "<<triple_nodes<<" side intervals "<<side_nodes
        <<" smallest width "<<triple_width<<'/'<<N<<endl;
}

void run(int id) {
    if(id==1){
        mu=555;gamma=24650;
        Z a[]={1794,4837,-2493,-9770,4516,100000,7007,-7697,-42766,-38859};
        for(int i=1,k=0;i<=4;i++)for(int j=0;j<i;j++)co[i][j]=a[k++];
    }else{
        mu=550;gamma=63600;
        Z a[]={1658,6025,-10832,-12138,16418,100000,8412,-7829,-67740,-3067};
        for(int i=1,k=0;i<=4;i++)for(int j=0;j<i;j++)co[i][j]=a[k++];
    }
    cap=Q*(id==1?27132:27136)/1000000;
    cap3=Q*33460/1000000;
    Z n,q;
    cin>>n>>q;assert(cin&&n==N&&q==Q);
    for(auto& x:p){
        cin>>x.s0>>x.s1>>x.c0>>x.c1>>x.t0>>x.t1
            >>x.x0>>x.x1>>x.L>>x.f;
        assert(cin);
    }
    moments();
    initialized_singles();
    quarters(id);
    initialized_pairs();
    check(0,0,0,0,N);
    cout<<"boxes "<<nodes<<" smallest width "<<width<<'/'<<N<<endl;
    check_triple();
}
}
#ifndef KS_NO_QUARTER_MAIN
int main(int argc,char** argv){
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    assert(argc==2);
    int id=atoi(argv[1]);
    assert(id==1||id==2);
    tuned::run(id);
}
#endif
