// 052g. Input from bases_thirteen.py, one family of bases per line.
// The partial graph contains all base edges plus the extras chosen on this branch.
// can[x] is an upper bound on the other endpoints of possible further extras at x.
#include <cassert>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
#include <cstdlib>
using namespace std;
using m=uint32_t;
using rows=array<m,32>;
int pop(m x){return __builtin_popcount(x);}
int low(m x){return __builtin_ctz(x);}
m bit(int i){return 1u<<i;}
#define FOR(i,s) for(m i=0, aux_##i=(s);aux_##i&&(i=low(aux_##i),true);aux_##i&=aux_##i-1)
int T,n;
rows bases,hit,start;
m shared,priv;
long long calls,attempts;
int high;
struct State {rows adj,can;};
constexpr int S0=10000;
int r[32],k0[32],maxk[32];
// Ordered five-tuples in base 30. Zero means no entry yet, -1 means infeasible.
vector<int> ids(30*30*30*30*30);
vector<int> seen;
struct List {int v[5],cap[5];m C,beyond;vector<m> allowed;};
vector<List> data5;
struct Signature{
    // p = vertices, e = edges lying in bases, a = edges with a shared completer.
    // req includes the mates and the neighbours on the pentagon. k-req counts
    // extra neighbours off the pentagon, without their multiplicities.
    int p[5],e[5],a[5],f[5],req[5],k[5],b[5],U[5],L[5],w[5];
    int budget,D;
    List* list;
    // Test a proposed degree vector using 052d (3)-(8).
    bool bound(){
        int cost=0,lo[5]={},hi[5]={S0,S0,S0,S0,S0},tot=0;
        for(int i=0;i<5;i++){
            int t=U[i];
            if(!e[i])t=min(t,T-4-k[(i+1)%5]);
            if(!e[(i+4)%5])t=min(t,T-4-k[(i+4)%5]);
            if(t<k[i])return false;
            cost+=max(0,k[i]-req[i]-(t-k[i]));
            f[i]=w[i]+k[i]-req[i];
            int q=b[i]+a[(i+4)%5]+a[i]+f[i];
            // outward upper for (1+u)(q-bu), scaled by 100
            int d=q-b[i];
            tot+=100*q+(d>=2*b[i]?100*(d-b[i]):(25*d*d+b[i]-1)/b[i]);
        }
        if(cost>D||tot<2618)return false;
        // lo and hi enclose S0 times the squared diagonal inner products.
        for(int it=0;it<4;it++){
            auto cap=[&](int i,int edge,int off,int near){
                int q=r[p[off]]-e[edge];
                int x=q>=a[edge]?lo[i]:hi[i];
                return (f[i]+a[near]+q)*S0+(a[edge]-q)*x;
            };
            for(int i=0;i<5;i++){
                int x=cap((i+4)%5,(i+3)%5,(i+3)%5,(i+4)%5);
                int y=cap((i+1)%5,(i+1)%5,(i+2)%5,i);
                if(min(x,y)<=S0)return false;
                hi[i]=min(hi[i],int(S0-1LL*S0*S0*(x+y-S0)/(1LL*x*y)));
            }
            for(int i=0;i<5;i++){
                int j=(i+2)%5,l=(i+3)%5;
                lo[i]=max(lo[i],(S0-hi[j])*(S0-hi[l])/S0);
                hi[i]=min(hi[i],((S0-lo[j])*(S0-lo[l])+S0-1)/S0);
                if(lo[i]>hi[i])return false;
            }
        }
        return true;
    }
    bool rec(int i,int rem){
        if(i==5){
            if(!bound())return false;
            m code=0,sum=0;
            for(int j=0;j<5;j++){
                code|=(k[j]-req[j])<<(4*j);
                sum+=k[j]-req[j];
            }
            assert(sum<32);
            list->allowed.push_back(code|(sum<<20));return true;
        }
        int t=min(U[i],req[i]+rem);
        if(i&&!e[i-1])t=min(t,T-4-k[i-1]);
        bool yes=false;
        for(int j=t;j>=L[i];--j){
            k[i]=j;
            if(rec(i+1,rem-(j-req[i])))yes=true;
        }
        return yes;
    }
    bool test(m C){
        m F=C;
        D=0;
        for(int i=0;i<T;i++)if(!(C&bases[i])&&(bases[i]&priv))++D;
        for(int i=0;i<5;i++){
            int x=p[i],y=p[(i+1)%5];
            F|=start[x];
            e[i]=bool(start[x]&bit(y));
            a[i]=bool(start[x]&start[y]&shared);
        }
        budget=D+pop(shared&~F);
        for(int i=0;i<5;i++){
            int x=p[i],j=(i+4)%5,l=(i+1)%5;
            int m0=r[p[j]]-e[j],m1=r[p[l]]-e[i];
            b[i]=m0+m1;
            w[i]=pop(start[x]&shared&~C)-a[j]-a[i];
            int q=b[i]+w[i]+a[j]+a[i];
            req[i]=k0[x]+(1-e[j])*r[p[j]]+(1-e[i])*r[p[l]];
            U[i]=maxk[x];
            L[i]=req[i]+max(0,2+max(m0,m1)-q);
            if(L[i]>U[i])return false;
            assert(U[i]-req[i]<8);
        }
        list->C=C;
        list->beyond=(bit(T)-1);
        for(int i=0;i<5;i++){
            list->v[i]=p[i];list->cap[i]=U[i]-req[i];list->beyond&=~hit[p[i]];
        }
        return rec(0,budget);
    }
};
// Filter the cached degree vectors by the current extra neighbours and by
// the mask of still available outside rays. Each outside neighbour belongs
// to only one vertex of the pentagon, unless it completes an edge to a base.
bool dynamic5(const State&S,const List&v){
    m C=v.C,used=C;
    for(int x:v.v)used|=S.adj[x];
    m lowbound=0,highbound=0;
    int count=0;
    m potential=0,free_bases=v.beyond;
    for(int i=0;i<5;i++){
        int x=v.v[i];
        m actual=S.adj[x]&~(C|start[x]);
        m opt=S.can[x]&~used;
        int cap=v.cap[i];
        FOR(y,actual&shared)cap-=r[y]-1;
        int k=pop(actual);
        if(k>cap)return false;
        lowbound|=k<<(4*i);highbound|=min(cap,k+pop(opt))<<(4*i);
        count+=k;potential|=opt;
        FOR(y,actual&priv)free_bases&=~hit[y];
    }
    m activ=0;FOR(y,potential&priv)activ|=hit[y];
    highbound|=(count+pop(potential&shared)+pop(free_bases&activ))<<20;
    // Five 3-bit counts plus a 5-bit total, each with a separate guard bit.
    // The guard survives a subtraction iff that field did not borrow.
    assert((highbound>>20)<32);
    constexpr m hi=0x2088888u;
    for(m a:v.allowed)
        if((((a|hi)-lowbound)&((highbound|hi)-a)&hi)==hi)return true;
    return false;
}
int num5(int x,int a,int b,int c,int y){
    int v[5]={x,a,b,c,y};
    int j=0;for(int i=1;i<5;i++)if(v[i]<v[j])j=i;
    int side=v[(j+1)%5]<v[(j+4)%5]?1:4;
    int q=v[j];
    for(int h=1;h<5;h++)q=q*30+v[(j+h*side)%5];
    return q;
}
bool possible5(int x,int a,int b,int c,int y,const State* dyn=nullptr){
    int q=num5(x,a,b,c,y);
    if(!ids[q]){
        m C=bit(x)|bit(a)|bit(b)|bit(c)|bit(y);
        seen.push_back(q);
        Signature s{{x,a,b,c,y}};
        data5.emplace_back();s.list=&data5.back();
        if(s.test(C))ids[q]=data5.size();
        else {ids[q]=-1;data5.pop_back();}
    }
    return ids[q]>0&&(!dyn||dynamic5(*dyn,data5[ids[q]-1]));
}
void init(){
    for(int q:seen)ids[q]=0;
    seen.clear();data5.clear();
    for(int x=0;x<n;x++){r[x]=pop(hit[x]);maxk[x]=T-r[x]-4-(r[x]<=2);}
    for(int x=0;x<n;x++){
        k0[x]=0;
        FOR(y,start[x])k0[x]+=r[y]-1;
    }
}
vector<m> pent;
bool push5(m q){
  FOR(i,q&priv) if(start[i]&priv&q)return false;
  for(m p:pent) if(!(p&q))return false;
  pent.push_back(q);
  return true;
}
bool add5(const State&S,int a,int b){
  FOR(i,S.adj[a]) FOR(j,S.adj[b]) FOR(k,S.adj[i]&S.adj[j]){
    if(!push5(bit(a)|bit(i)|bit(k)|bit(j)|bit(b)))return false;
  }
  return true;
}
// Remove pairs at distance <=3, then pairs closing forbidden pentagons.
void redo(State& S){
    // bad records length-two walks passing through a private-private edge.
    rows two,bad{};
    for(int i=0;i<n;i++){
        m q=bit(i)|S.adj[i];
        FOR(j,S.adj[i]){
            q|=S.adj[j];
            if(priv&bit(j))bad[i]|=S.adj[j]&((priv&bit(i))?~0u:priv);
        }
        two[i]=q;
    }
    for(int i=0;i<n;i++){
        m q=two[i];
        FOR(j,S.adj[i]) q|=two[j];
        FOR(j,two[i]){
            q|=bad[j];
            if(priv&bit(i))q|=two[j]&priv;
        }
        FOR(j,bad[i])q|=two[j];
        S.can[i]&=~q;
    }
    // A second pentagon cannot avoid an existing one.
    for(m p:pent){
        m left=(bit(n)-1)&~p;
        rows reach;
        FOR(i,left){
            reach[i]=S.adj[i]&left;
            FOR(j,S.adj[i]&left)reach[i]|=S.adj[j]&left;
        }
        FOR(i,left){
            m forbid=0;
            FOR(j,reach[i])forbid|=reach[j];
            S.can[i]&=~forbid;
        }
    }
    for(int i=0;i<n;i++){
        FOR(j,S.can[i]&(bit(i)-1)){
            FOR(k,two[i]&two[j]){
                int a=low(S.adj[i]&S.adj[k]),c=low(S.adj[j]&S.adj[k]);
                if(!possible5(i,a,k,c,j,&S)){
                    S.can[i]^=bit(j);S.can[j]^=bit(i);
                    break;
                }
            }
        }
    }
}
int best;
m bestset;
// Find a current exact selection minimising the number of still possible
// extra pairs within it. Zero such pairs gives a permanent colouring.
void select_rays(m left,m used,m chosen,int cost,const State&S){
    ++attempts;
    if(!left){best=cost;bestset=chosen;return;}
    m choices=0;
    int least=4;
    FOR(i,left){
        m q=bases[i]&~used;
        int count=pop(q);
        if(!count)return;
        if(count<least){least=count;choices=q;}
    }
    int order[3],cand[3],size=0;
    FOR(x,choices){
        int c=cost+pop(chosen&S.can[x]);
        if(c>=best)continue;
        int score=64*c+pop(~used&S.can[x])-16*pop(hit[x]);
        int k=size++;
        while(k&&order[k-1]>score){order[k]=order[k-1];cand[k]=cand[k-1];--k;}
        order[k]=score;cand[k]=x;
    }
    for(int i=0;i<size;i++){
        int x=cand[i], c=cost+pop(chosen&S.can[x]);
        if(c>=best)continue;
        select_rays(left^hit[x],used|S.adj[x]|bit(x),chosen|bit(x),c,S);
        if(!best)return;
    }
}
int search(State&S,int depth=0){
    ++calls;
    high=max(high,depth);
    redo(S);
    for(m C:pent){
        m left=C;
        int v[5];
        for(int i=0;i<5;i++){v[i]=low(left&(i?S.adj[v[i-1]]:C));left^=bit(v[i]);}
        if(!possible5(v[0],v[1],v[2],v[3],v[4],&S))return 0;
    }
    best=100;bestset=0;select_rays(bit(T)-1,0,0,0,S);
    if(!best)return 0;
    if(!bestset)return 1;
    m D=bestset;
    while(D){
        int i=low(D);D&=D-1;
        FOR(j,D&S.can[i]){
            size_t mark=pent.size();
            if(add5(S,i,j)){
                State child=S;
                child.adj[i]|=bit(j);child.adj[j]|=bit(i);
                int ret=search(child,depth+1);
                if(ret)return ret;
            }
            pent.resize(mark);
            S.can[i]^=bit(j);S.can[j]^=bit(i);
        }
    }
    return 0;
}
int main(){
#ifdef NDEBUG
    cerr<<"Compile with assertions enabled.\n";
    return 2;
#endif
    int c=0,ns=0,n0=0,n1=0; long long tot=0,most=0;
    string line;
    while(getline(cin,line)){
        ++c;replace(line.begin(),line.end(),',',' ');
        istringstream in(line);
        n=T=0;hit={};bases={};start={};shared=priv=0;
        int i,j,k;
        while(in>>i>>j>>k){
            assert(T<13&&min({i,j,k})>=0&&max({i,j,k})<30&&i!=j&&j!=k&&k!=i);
            n=max({n,i+1,j+1,k+1});
            bases[T]=bit(i)|bit(j)|bit(k);
            for(int x:{i,j,k}){hit[x]|=bit(T);start[x]|=bases[T]^bit(x);}
            ++T;
        }
        assert(T==13&&(n==29||n==30));
        for(int x=0;x<n;x++)assert(hit[x]&&pop(hit[x])<=4);
        State S={start,{}};
        for(int x=0;x<n;x++){
            S.can[x]=bit(n)-1;
            (pop(hit[x])==1?priv:shared)|=bit(x);
        }
        init();pent.clear();bool ok=true;
        for(int x=0;x<n&&ok;x++){
            m z=0;
            FOR(i,start[x]){
                m shell=start[i]&~(bit(x)|start[x]);
                if(shell&z){ok=false;break;}
                FOR(j,shell)FOR(k,start[j]&z)FOR(u,start[k]&start[x]){
                    m p=bit(x)|bit(i)|bit(j)|bit(k)|bit(u);
                    if(x==low(p)&&(!push5(p)||!possible5(x,i,j,k,u)))ok=false;
                }
                z|=shell;
            }
        }
        if(!ok){++ns;continue;}
        calls=attempts=high=0;
        int ret=search(S);
        if(!ret)++n0;else ++n1;
        most=max(most,calls);
        tot+=calls;
        if(ret||calls>1000000)cout<<c<<" "<<ret<<" "<<calls<<" "<<attempts<<" "<<high<<endl;
    }
    cout<<"input "<<c<<" initial "<<ns<<" proofs "<<n0<<" failures "<<n1
        <<" calls "<<tot<<" largest "<<most<<endl;
    return n1||!c;
}
