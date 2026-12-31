// Four-mark check for 057ze. Input from two_quarters.py.
#define KS_NO_QUARTER_MAIN
#include "two_quarters.cpp"

namespace tuned {
Z cases=0,inner=0,outer=0,pot=0;
int width4=N;
Z endp[13][L];
void setup() {
    for(int i=0;i<L;i++)endp[0][i]=end_upper[i];
    for(int l=1;l<13;l++) for(int i=0;i<L>>l;i++)
        endp[l][i]=max(endp[l-1][2*i],endp[l-1][2*i+1]);
}
// One side of a mark. Effective angle in [a0,a1], true angle
// at most hi. The nearest mark on the other side caps the height.
struct Piece {
    int a0,a1,hi;
    Z top;
    Z loss(int j,int r)const {
        return unique_triangle(a0,a1,hi,j,j+r,top)+
          unique_triangle(a0,a1,hi,L-j-r,L-j,top);
    }
};
struct Mark {
    int a;
    Piece left,right;
    Z cost(int b,int r)const {
        return excess[r][(a/r)*(N/r)+b/r]+left.loss(b,r)+right.loss(b,r);
    }
    void make(int i,int prev,int next,int w) {
        a=min(i,L-i-w);
        int l=prev<0?i:max(0,i-prev-w);
        int h=next<0?L-i-w:max(0,next-i-w);
        left={l,i+w-(prev<0?0:prev),i+w,next<0?Q:pos(Q-p[h].c1)};
        right={h,(next<0?L:next+w)-i,L-i,prev<0?Q:pos(Q-p[l].c1)};
    }
};
struct Dot {Z l,h;void make(int a,int b,int w) {
    int k=abs(a-b);
    l=p[max(0,k-w)].s0;
    h=p[k+w].s1;
}};
template<int T,int U>
struct Group {
    static constexpr int V=T+U;
    int a[V],w;Z need;
    Mark y[V];
    Dot s[T][U];
    Z calc(int k,int n,int r) {
        if(n==2) {
            int m=L/w;
            return pairtab[w][(a[k]/w)*m+(L-a[k+1]-w)/w];
        }
        // Round the own azimuths to corners preserving their order.
        Z score=(n+1)*(w*w/2+2)-Q/3;
        for(int i=k;i<k+n;i++)score+=endp[r][a[i]/w];
        Z m=p[a[k]].f,nx=p[a[k]+w].f;
        for(int i=k+1;i<k+n;i++) {
            int d=a[i]-a[i-1];
            Z l=m+p[d].f,h=max(nx+p[d].f,m+p[d+w].f);
            if(d)l=max(l,nx+p[d-w].f);
            m=l;nx=h;
        }
        return score+max(m+p[L-a[k+n-1]].f,nx+p[L-a[k+n-1]-w].f);
    }
    // With the smaller quarter's opposite angles fixed in boxes
    // of width step, minimise the cost of mark i independently.
    // The returned lower bound can be clipped at limit.
    Z low(int i,int b,int r,int c,int d,int step,Z limit) {
        inner++;
        const auto& x=y[i];
        Z z=excess[r][(x.a/r)*(N/r)+b/r];
        if(z>=limit)return limit;
        z+=price2(s[i][0].l,s[i][0].h,b,r,c,step)*mu/1000000;
        if constexpr(U==2)z+=price2(s[i][1].l,s[i][1].h,b,r,d,step)*mu/1000000;
        if(z>=limit)return limit;
        z+=x.left.loss(b,r)+x.right.loss(b,r);
        if(z>=limit||r==step)return min(z,limit);
        limit=low(i,b+r/2,r/2,c,d,step,limit);
        if(z>=limit)return limit;
        return low(i,b,r/2,c,d,step,limit);
    }
    // Subdivide both opposite angles c,d for 2+2, just c for 3+1.
    bool done(int c,int d,int r) {
        outer++;
        Z z=y[T].cost(c,r);
        if constexpr(U==2)z+=y[T+1].cost(d,r);
        for(int i=0;i<T&&z<need;i++)z+=low(i,0,N,c,d,r,need-z);
        if(z>=need)return true;
        if(r==w)return false;
        int e=r/2;
        for(int i=(1<<U)-1;i>=0;i--)
            if(!done(c+(i&1)*e,d+(i>>1)*e,e))return false;
        return true;
    }
    void solve(int l,Z target){
        w=1<<l;
        for(int i=1;i<V;i++)
            if(i!=T&&a[i]<a[i-1])return;
        // Reflection and, for 2+2, interchange of quarters.
        if(a[0]+a[T-1]+w>L)return;
        if constexpr(T==U)if(a[0]>min(a[T],L-a[V-1]-w))return;
        cases++;
        width4=min(width4,w);
        need=calc(0,T,l)+calc(T,U,l)-target;
        if(need<=0)return;
        pot++;
        for(int i=0;i<V;i++)
            y[i].make(a[i],i==0||i==T?-1:a[i-1],i==T-1||i==V-1?-1:a[i+1],w);
        for(int i=0;i<T;i++)for(int j=0;j<U;j++)s[i][j].make(a[i],a[T+j],w);
        if(done(0,0,N))return;
        if(!l){
            cerr<<"unresolved";
            for(int i:a)cerr<<" "<<i;
            cerr<<" at "<<cases<<" boxes "<<inner<<" nodes"<<endl;
            exit(1);
        }
        Group next;
        for(int j=0;j<(1<<V);j++){
            for(int i=0;i<V;i++)next.a[i]=a[i]+((j>>i&1)<<(l-1));
            next.solve(l-1,target);
        }
    }
    void top(Z target) {
        cases=inner=outer=pot=0;
        width4=N;
        for(int j=0;j<(1<<V);j++){
            for(int i=0;i<V;i++)a[i]=(j>>i&1)*N;
            solve(11,target);
        }
        cout<<T<<" + "<<U<<" : "<<cases<<" boxes "<<pot<<" positive, "<<outer<<" trees "<<inner<<" intervals, min width "<<width4<<endl;
    }
};
}

namespace tuned {
void one_quarter() {
    // Gap recurrence from 057zc for marks all in one quarter.
    constexpr Z K[]={0,15000,20500,25000,30000};
    array<Z,L+1> old,next;
    for(int k=1;k<=4;k++) {
        Z best=-Q;
        for(int i=0;i<=L;i++) {
            Z z=p[i].f;
            if(k>1){
                z=-Q;
                for(int j=0;j<=i;j++)z=max(z,old[j]+p[i-j].f);
            }
            next[i]=z+grid_upper[i]+2;
            best=max(best,next[i]+p[L-i].f-Q/3+2);
        }
        old=next;
        cout<<"one quarter "<<k<<" marks "<<up_micro(best)<<endl;
        assert(up_micro(best)<=K[k]);
    }
}
Z cap4;
void initialize(int id) {
    if(id==1){
        mu=567;gamma=25750;
        Z a[]={1187,10398,-26368,-20331,54826,77838,12657,-30216,-97487,100000};
        for(int i=1,k=0;i<=4;i++)for(int j=0;j<i;j++)co[i][j]=a[k++];
    }else{
        mu=571;gamma=68300;
        Z a[]={1244,10124,-25323,-19760,53098,79838,12332,-30026,-97493,100000};
        for(int i=1,k=0;i<=4;i++)for(int j=0;j<i;j++)co[i][j]=a[k++];
    }
    cap=Q*(id==1?27054:27035)/1000000;
    cap3=Q*(id==1?33550:33570)/1000000;
    cap4=Q*(id==1?38510:38545)/1000000;
    Z n,q;
    cin>>n>>q;assert(cin&&n==N&&q==Q);
    for(auto& x:p){
        cin>>x.s0>>x.s1>>x.c0>>x.c1>>x.t0>>x.t1
            >>x.x0>>x.x1>>x.L>>x.f;
        assert(cin);
    }
    moments();
    initialized_singles();

    initialized_pairs();
}
}
int main(int argc,char** argv){
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    assert(argc==2);
    int id=atoi(argv[1]);
    assert(id==1||id==2);
    tuned::initialize(id);
    tuned::one_quarter();
    tuned::check(0,0,0,0,N);
    cout<<"boxes "<<tuned::nodes<<" smallest width "<<tuned::width<<'/'<<N<<endl;
    tuned::check_triple();
    tuned::setup();
    tuned::Group<2,2>().top(tuned::cap4);
    tuned::Group<3,1>().top(tuned::cap4);
}
