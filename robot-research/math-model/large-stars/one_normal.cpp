// 057zp. X absent, Y present, eleven rays off both planes.
// 057zu with KS_OMIT_SECOND. Both directions present, X dropped
// from a smallest active contradiction at Y. There are ten or
// eleven old rays off both planes. The n graph bits are 0 to n-1.
// Masks for the X-leaves separately use bits 0 through L-1.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <squared_intervals.hpp>
using namespace std;
using B=uint32_t;
B bit(int i){return B(1)<<i;}
int low(B t){return countr_zero(t);}
#ifdef KS_OMIT_SECOND
constexpr bool omit=true;
constexpr int n=KS_OMIT_SECOND;
static_assert(n==10||n==11);
#else
constexpr bool omit=false;
constexpr int n=11;
#endif
constexpr B F=(B(1)<<n)-1;
B g[n],inside;vector<B>tri,edges,trans;
int t,id;
long long trials=0,passed=0;

// Strict comparisons of absolute projections at marked pairs.
bool dag(B marks){
    B adj[n]{};
    for(B f=marks;f;f&=f-1){
        B e=edges[low(f)];int x=low(e),y=low(e&(e-1));
        adj[y]=g[x]&~bit(y);adj[x]=g[y]&~bit(x);
    }
    B left=F;
    while(left){
        B ready=0;
        for(B f=left;f;f&=f-1)if(!(adj[low(f)]&left))ready|=bit(low(f));
        if(!ready)return false;
        left&=~ready;
    }
    return true;
}
// Weight-one rays form a bipartite graph. Every other ray is
// perpendicular to at most two of them.
bool cone(B S){
    for(auto adj:g)if(popcount(adj&S)>2)return false;
    B left=S,a=0,b=0;
    while(left){
        B z=bit(low(left));
        B* colour=&a;
        while(z){
            if(z&(colour==&a?b:a))return false;
            z&=left;
            left&=~z;
            *colour|=z;
            B v=0;
            for(B f=z;f;f&=f-1)v|=g[low(f)]&S;
            z=v;
            colour=colour==&a?&b:&a;
        }
    }
    return true;
}
// Propagate weights in every triple and marked pair. A weight
// cannot vanish. Zero in this array denotes an unknown weight.
int w[n],occ[n];
bool weights(B S,B marked){
    fill(w,w+n,0);
    for(B f=S;f;f&=f-1)w[low(f)]=1;
    vector<B>blocks=tri;
    for(B f=marked;f;f&=f-1)blocks.push_back(edges[low(f)]);
    bool change;
    do{
        change=false;
        for(B b:blocks){
            int sum=1;B missing=0;
            for(B f=b;f;f&=f-1){
                int j=low(f);
                if(w[j])sum-=w[j];
                else missing|=bit(j);
            }
            if(!missing&&sum)return false;
            if(popcount(missing)==1){
                if(!sum)return false;
                w[low(missing)]=sum;
                if(sum==1)S|=missing;
                change=true;
            }
        }
    }while(change);
    return cone(S);
}
struct Side{
    B label[8]{},neighbors[8]{};
    // A row of use lists simultaneously selected leaves in an
    // otherwise valid choice. Two of them must be perpendicular.
    vector<B> use;
    B markmask[8]{};
    int role[8]{};
    bool take(int j,B c){
        B nb=0;
        for(B f=c;f;f&=f-1)nb|=g[low(f)];
        if((neighbors[j]&nb)||(label[j]&nb))return false;
        label[j]|=c;neighbors[j]|=nb;
        return true;
    }
    void drop(int j,B c){
        B nb=0;
        for(B f=c;f;f&=f-1)nb|=g[low(f)];
        label[j]&=~c;neighbors[j]&=~nb;
    }
};
long long allocations=0,rough=0,viable=0;
long long minimal=0,attempts=0;
struct Planner{
    B s,marks,h;
    int L,na;
    B atoms[12];
    vector<B> options;
    struct Pick{
        B neighbours[8]{};
        B adj[8]{};
    };
    int R;
    B ymarks;
    // F followed by the X-leaves. All pair and triple contexts
    // at Y=1 are known. Check independent choices after deletions.
    struct Active{
        B contexts[24],home[21]{},adj[21]{};
        int m=0;
        void add(B b){
            assert(m<24);
            contexts[m]=b;
            for(B f=b;f;f&=f-1)home[low(f)]|=bit(m);
            ++m;
        }
        bool possible(B left,B no)const{
            if(!left)return true;
            B choices=0;int best=4;
            for(B f=left;f;f&=f-1){
                B v=contexts[low(f)]&~no;
                int k=popcount(v);
                if(!k)return false;
                if(k<best){best=k;choices=v;}
            }
            for(B f=choices;f;f&=f-1){
                int j=low(f);
                if(possible(left&~home[j],no|adj[j]))return true;
            }
            return false;
        }
        bool erasures(int L)const{
            B left=bit(m)-1;
            if(omit||L==7){
                for(int i=0;i<n;i++)if(!possible(left&~home[i],0))return false;
                return true;
            }
            for(int i=0;i<n;i++)for(int j=i+1;j<n+L;j++)for(int k=j+1;k<n+L;k++){
                B rem=left&~(home[i]|home[j]|home[k]);
                if(popcount(rem)<=11&&!possible(rem,0))return false;
            }
            return true;
        }
    };
    // Add a formal normal for each Y pair and singleton. These may
    // coincide. Add h if used and both centres, then test each
    // possible A in the forced case.
    bool geometry(const Active& b,B special){
        bool forcedA=!omit&&(R-na-bool(h)==3);
        int k=n+L;
        B adj[31]{};
        for(int i=0;i<k;i++)adj[i]=b.adj[i];
        auto link=[&](int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);};
        B ys=0;
        for(B f=ymarks;f;f&=f-1){
            for(B a=edges[low(f)];a;a&=a-1)link(k,low(a));
            ys|=bit(k++);
        }
        for(B f=s;f;f&=f-1){
            int i=low(f),j=low(b.adj[i]&~F);
            link(k,i);link(k,j);
            ys|=bit(k++);
        }
        int H=(h||forcedA)?k++:-1;
        int X=k++,Y=k++;
        assert(k<=31);
        for(B f=ys;f;f&=f-1)link(low(f),Y);
        for(int j=0;j<L;j++)link(n+j,X);
        if(H>=0){link(H,X);link(H,Y);}
        if(h)for(B f=edges[low(h)];f;f&=f-1)link(H,low(f));
        static cosine::Test ct;
        for(B t=forcedA?special:bit(0);t;t&=t-1){
            int j=n+low(t);
            if(forcedA)link(H,j);
            ++attempts;
            if(!ct.refuted(k,adj,1))return true;
            if(forcedA){adj[H]&=~bit(j);adj[j]&=~bit(H);}
        }
        return false;
    }
    bool check_final(const Side& a,const Pick& p,B special){
        Active b;
        for(int i=0;i<n;i++)b.adj[i]=g[i];
        for(B t:tri)b.add(t);
        for(B t=ymarks|h;t;t&=t-1)b.add(edges[low(t)]);
        for(int j=0;j<L;j++){
            b.adj[n+j]=a.label[j]|(p.adj[j]<<n);
            for(B u=a.label[j];u;u&=u-1)b.adj[low(u)]|=bit(n+j);
            if(a.label[j]&s)b.add((a.label[j]&s)|bit(n+j));
            for(B t=marks;t;t&=t-1)if(a.label[j]&edges[low(t)])b.add(edges[low(t)]|bit(n+j));
        }
        assert(b.m==R);
        if(!b.erasures(L))return false;
        ++minimal;
        return geometry(b,special);
    }
    // Handle deletions entirely among leaves by reusing the
    // independent choices on F. bad lists individual impossibilities
    // and forced lists leaves that must be selected when retained.
    B canA;
    B forced[256],bad[256];
    bool after_deletion(const Pick& p)const{
        for(B d=1;d<bit(L);d++)if(popcount(d)==(omit||L==7?1:R<=14?3:4)){
            bool ok=false;
            for(int i=0;i<int(options.size());i++)if(!(bad[i]&~d)){
                B f=forced[i]&~d;
                bool hit=false;
                for(B a=f;a;a&=a-1)if(p.adj[low(a)]&f){hit=true;break;}
                if(!hit){ok=true;break;}
            }
            if(!ok)return false;
        }
        return true;
    }
    // For t+b=3, A must be present. Its group cannot carry
    // a known integer weight. Test the equality case of 056y.
    void finish(Side& a){
        ++allocations;
        bool special=!omit&&(R-na-bool(h)==3);
        canA=0;
        if(special){
            for(int j=0;j<L;j++){
                if(a.label[j]&s)continue;
                int count=0;bool ok=true;
                for(B t=a.label[j];t;t&=t-1){
                    int f=low(t);
                    int k=occ[f]-bool(a.markmask[j]&bit(f));
                    if(w[f]||k>1){ok=false;break;}
                    count+=k;
                }
                if(ok&&count==2)canA|=bit(j);
            }
            if(!canA)return;
        }else canA=bit(L);
        B available[8]{};
        for(int i=0;i<L;i++)for(int j=0;j<i;j++)
            if(!(a.label[i]&a.neighbors[j])){
                available[i]|=bit(j);available[j]|=bit(i);
            }
        a.use.clear();
        assert(options.size()<=256);
        for(int i=0;i<int(options.size());i++){
            B u=options[i],pick=0,error=0;
            for(int j=0;j<L;j++){
                if(!(u&a.label[j]))pick|=bit(j);
                else if(popcount(u&a.markmask[j])!=a.role[j])error|=bit(j);
            }
            forced[i]=pick;bad[i]=error;
            if(error)continue;
            bool fight=false;
            for(B f=pick;f;f&=f-1)if(available[low(f)]&pick){fight=true;break;}
            if(!fight)return;
            a.use.push_back(pick);
        }
        ++rough;
        Pick z;
        for(int i=0;i<L;i++)z.neighbours[i]=available[i];
        if(!destroy(a,z))return;
        ++viable;

    }
    // Branch on the first blocking pair inside a short
    // unmet row. Perpendicular pairs on one plane are a matching.
    bool destroy(const Side& a,Pick p){
        int score=1000;B best=0;
        for(B req:a.use){
            int c=0;
            for(B f=req;f;f&=f-1){
                int i=low(f);
                if(p.adj[i]&req){c=-1;break;}
                c+=popcount(p.neighbours[i]&req);
            }
            if(c==0)return false;
            if(c>0&&c<score){score=c;best=req;}
        }
        if(!best){
            B can=canA;
            for(int i=0;i<L;i++)if(p.adj[i])can&=~bit(i);
            if(!can)return false;
            return after_deletion(p)&&check_final(a,p,can);
        }
        for(B f=best;f;f&=f-1){
            int i=low(f);
            for(B z=p.neighbours[i]&best&(f&(f-1));z;z&=z-1){
                int j=low(z);
                p.neighbours[i]&=~bit(j);p.neighbours[j]&=~bit(i);
                Pick q=p;
                for(int k=0;k<L;k++)q.neighbours[k]&=~(bit(i)|bit(j));
                q.neighbours[i]=q.neighbours[j]=0;
                q.adj[i]=bit(j);q.adj[j]=bit(i);
                if(destroy(a,q))return true;
            }
        }
        return false;
    }
    // Optional contacts to leaves. Every vertex of degree
    // one in F must have a neighbour on each plane.
    void assign(Side& a,B left){
        if(!left){finish(a);return;}
        int f=low(left);left^=bit(f);
        for(int j=0;j<L;j++)if(a.take(j,bit(f))){
            assign(a,left);a.drop(j,bit(f));
        }
        if(popcount(g[f])>1)assign(a,left);
    }
    B spare;
    // Each X pair or singleton is assigned as a unit.
    // Partition units by their completing X-leaf.
    void partition(Side& a,int at,int groups){
        if(groups+na-at<L)return;
        if(at==na){assign(a,spare);return;}
        B c=atoms[at];
        for(int j=0;j<=groups&&j<L;j++){
            if((a.markmask[j]&s)&&(c&s))continue;
            if(!a.take(j,c))continue;
            a.markmask[j]|=c;a.role[j]++;
            partition(a,at+1,groups+(j==groups));
            a.drop(j,c);a.markmask[j]&=~c;a.role[j]--;
        }
    }
    void prepare(B S,B x,B y,B H,int cap){
        s=S;marks=x;ymarks=y;h=H;
        options.clear();
        for(B u:trans){
            bool ok=true;
            for(B f=y|h;f;f&=f-1)if(!(u&edges[low(f)])){ok=false;break;}
            if(ok)options.push_back(u);
        }
        na=0;spare=F&~s;
        if(h)spare&=~edges[low(h)];
        for(B f=x;f;f&=f-1){
            B c=edges[low(f)];
            atoms[na++]=c;
            spare&=~c;
        }
        for(B f=s;f;f&=f-1)atoms[na++]=bit(low(f));
        for(L=18-n;L<=cap;L++){
            Side a;
            partition(a,0,0);
        }
    }
};
void trial(B s,B x,B y,B h,int R){
    ++trials;
    if(!dag(x|h)||!dag(y|h)||!weights(s,x|y|h))return;
    if(omit){
        // A vertex on an X mark is in an active triangle and
        // needs degree at least two within the n-vertex graph.
        for(B t=x;t;t&=t-1)
            for(B f=edges[low(t)];f;f&=f-1)
                if(popcount(g[low(f)])<2)return;
    }
    if(h){
        for(B f=edges[low(h)];f;f&=f-1)if(popcount(g[low(f)])<2)return;
    }
    int r[n]{};
    for(auto b:tri)for(B f=b;f;f&=f-1)r[low(f)]++;
    for(B f=x|y|h;f;f&=f-1)
        for(B a=edges[low(f)];a;a&=a-1)r[low(a)]++;
    for(B f=s;f;f&=f-1)r[low(f)]++;

    ++passed;
    copy(r,r+n,occ);
    Planner plan;
    plan.R=R;
    plan.prepare(s,x,y,h,8-bool(h));
}
// Mark edges outside triangles with X,Y,h respecting the
// two matching conditions.
void solve(int i,B s,B x,B y,B h,B ux,B uy,int a,int b,int e,int R){
    if(!(a||b||e)){
        if((inside|s|ux|uy)==F)trial(s,x,y,h,R);
        return;
    }
    if(int(edges.size())-i<a+b+e)return;
    B v=edges[i];int j=i+1;
    solve(j,s,x,y,h,ux,uy,a,b,e,R);
    if(v&s)return;
    if(a&&!(ux&v))solve(j,s,x|bit(i),y,h,ux|v,uy,a-1,b,e,R);
    if(b&&!(uy&v))solve(j,s,x,y|bit(i),h,ux,uy|v,a,b-1,e,R);
    if(e&&!((ux|uy)&v))solve(j,s,x,y,bit(i),ux|v,uy|v,a,b,e-1,R);
}
int main(){
#ifdef NDEBUG
    return 1;
#endif
    while(cin>>g[0]){
        ++id;
        if(omit&&id%2500==0)cerr<<"graphs "<<id<<" intervals "<<attempts<<" unresolved "<<viable<<"\n";
        for(int i=1;i<n;i++)cin>>g[i];assert(cin);
        tri.clear();inside=0;edges.clear();
        for(B a=F;a;a&=a-1){
            int i=low(a);
            for(B b=g[i]&(a&(a-1));b;b&=b-1){
                int j=low(b);
                B c=g[i]&g[j];
                if(!c)edges.push_back(bit(i)|bit(j));
                else if(low(c)>j){B t=c|bit(i)|bit(j);tri.push_back(t);inside|=t;}
            }
        }
        t=tri.size();trans.clear();
        for(B u=0;u<=F;u++){
            bool ok=true;
            for(B f=u;f;f&=f-1)if(g[low(f)]&u){ok=false;break;}
            if(ok)for(B b:tri)if(!(b&u)){ok=false;break;}
            if(ok)trans.push_back(u);
        }
        for(B s=0;s<=F;s++){
            int z=popcount(s);
            if(z<3||z>8||!cone(s))continue;
            if(omit){
                // Here a counts triples completed by an old X-leaf
                // and b counts all old pair contexts within F,
                // including those completed by h.
                for(int a=max(0,18-n-z);a+z<=8&&2*a+z<=n;a++){
                    for(int b=0;b+z<=8&&2*b+z<=n;b++){
                        if(n==11&&t+b<3)continue;
                        solve(0,s,0,0,0,0,0,a,b,0,t+z+a+b);
                    }
                }
                continue;
            }
            for(int e=0;e<=1;e++)for(int mx=3;mx<=4-e;mx++){
                int a=n-z-e-mx;
                if(a<0||2*a+2*e+z>n||t+a<3)continue;
                for(int b=0;b*2+z+2*e<=n;b++){
                    if(t+b<3||int(edges.size())<a+b+e)continue;
                    int R=t+z+a+b+e;
                    solve(0,s,0,0,0,0,0,a,b,e,R);
                }
            }
        }
    }
    assert(cin.eof()&&id==(n==11?20112:3839));
    cerr<<"graphs "<<id<<" markings "<<trials<<" retained "<<passed
        <<" assignments "<<allocations<<" needing matching search "<<rough
        <<" partial matchings after deletions "<<minimal
        <<" intervals "<<attempts<<" unresolved "<<viable<<"\n";
    return viable?2:0;
}
