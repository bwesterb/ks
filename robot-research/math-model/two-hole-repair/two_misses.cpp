// 107zzr. When only two bases are missable, grow the others
// first. Then cover ordinary and private restoration rows.
#include "even-bases/frame_profile.hpp"
using Mask=U;
using Graph=array<Mask,30>;
int first(Mask x){return fst(x);}
#include "linear.hpp"

long long diagrams=0,signs=0,nodes=0;
constexpr Mask mask(Mask x){return x&-x;}
#define EACH(i,m) for(auto i=(m);i;i&=i-1)
constexpr int M[]{0,0,1,3,4,6,7,9,11,13,16,18,21,24,26,28,31,33,36,39,42,45,48,51,55,59,62,65,68,72,75};

using Part=__uint128_t;
struct Row{
   Part a,b;
   constexpr Row(Part x=0,Part y=0):a(x),b(y){}
   Row operator&(Row x)const{return Row(a&x.a,b&x.b);}
   Row operator^(Row x)const{return Row(a^x.a,b^x.b);}
   void operator^=(Row x){a^=x.a;b^=x.b;}
   void operator|=(Row x){a|=x.a;b|=x.b;}
   // Only the unit row is shifted.
   Row operator<<(int i)const{assert(a==1&&!b);return i<128?Row(a<<i):Row(0,a<<(i-128));}
   Row& operator&=(Row x){a&=x.a;b&=x.b;return *this;}
   Row operator~()const{return Row(~a,~b);}
   Row operator-(int i)const{assert(i==1);return Row(a-1,b-!a);}
   explicit operator bool()const{return a||b;}
   friend bool operator==(const Row& x,const Row& y)=default;
};
constexpr Row one=1;
int highbit(Row v){
   Part t=v.b?v.b:v.a;
   return (v.b?128:0)+(uint64_t(t>>64)?127-countl_zero(uint64_t(t>>64)):63-countl_zero(uint64_t(t)));
}
constexpr int sign_bits=256;
#include "extra_signs.hpp"
Kernel ker;

int T,n,P,H,dbl,N;
U mark;
Set partial,leaf,start;
long long built=0,passed=0,edges=0,full=0;
Mask near(const Graph& g,int x){
   Mask z=g[x]|bit(x);
   for(int i=1;i<3;i++){EACH(t,z) z|=g[fst(t)];}
   return z;
}
bool add(Graph& g,Mask b){
   EACH(t,b)if((near(g,fst(t))&b)!=mask(t))return false;
   EACH(t,b)g[fst(t)]|=b^mask(t);
   return true;
}
#include "squared_intervals.hpp"
cosine::Test bounds;
long long search_nodes=0,rowpass=0,terminal=0,leftov=0;
int highest=0;
struct Search{
   Graph g,cur{},options{};
   Mask iss[30]{},bases[24]{},worst,priv,W;
   Row where[30]{};
   int t,tot;
   // live holds all independent full rows. near[i] also admits
   // rows struck exclusively by edges at i. solo[j] stores the
   // witnesses for the necessity of the j-th added edge.
   struct State{Row live,near[30],solo[21];};
   int low(Row x){Part y=x.a?x.a:x.b;return (x.a?0:128)+(uint64_t(y)?countr_zero(uint64_t(y)):64+countr_zero(uint64_t(y>>64)));}
   void lists(Mask s,Mask ban,Mask uncovered){
       if(!uncovered){
           assert(tot<256);
           EACH(y,s)where[fst(y)]|=Row(1)<<tot;
           ++tot;return;
       }
       Mask best=0;int cost=4;
       EACH(t,uncovered){
           Mask next=bases[fst(t)]&~ban;
           int k=cnt(next);
           if(!k)return;
           if(k<cost){best=next;cost=k;if(k==1)break;}
       }
       EACH(y,best){
           int i=fst(y);
           lists(s|bit(i),ban|g[i],uncovered&~iss[i]);
       }
   }
   void dfs(int dep,State const& z,Graph opt){
       ++search_nodes;
       // Any restored ray still lacking an incident conflict
       // on one of its possible rows needs a future edge.
       Mask oblig=0,degree[30];
       int o=0,m=0,cross=0;
       EACH(t,worst){
           int i=fst(t);
           if(!z.near[i])return;
           if(!(z.near[i]&~z.live))oblig|=bit(i);
       }
       for(int i=0;i<N;i++){
           int d=cnt(cur[i]);if(d==2)oblig|=bit(i);
           degree[i]=d+bool(oblig&bit(i));
           m+=degree[i];
           if(W&bit(i))cross+=cnt(cur[i]&W);
           else o+=degree[i];
       }
       if(m>2*M[N]||2*o+cross>2*(M[N]+M[N-cnt(W)]))return;
       for(int j=0;j<t;j++){
           int sum=0;EACH(i,bases[j])sum+=degree[fst(i)];
           if(sum>N-12)return;
       }
       if(!z.live){
           if(oblig)return;
           ++terminal;
           if(!Linear().reduce(cur,N))return;
           if(!bounds.refuted(N,cur.data(),6))++leftov;
           return;
       }
       if(3*t+dep>=M[N])return;
       int best=999;
       Mask edges[30]{},nearby[30]{};
       Graph eligible{};
       for(int i=0;i<N;i++){
           Mask a=opt[i];
           if(!a)continue;
           nearby[i]=near(cur,i);
           EACH(t,a&~nearby[i]&(bit(i)-1)){
               int j=fst(t);
               Row hit=z.live&where[i]&where[j];
               if(!hit)continue;
               bool good=true;
               for(int k=0;k<dep;k++)if(!(z.solo[k]&~hit)){good=false;break;}
               if(!good)continue;
               eligible[i]|=bit(j);eligible[j]|=bit(i);
           }
       }
       // Branch on a short obligation, excluding earlier alternatives.
       int x=-1;
       EACH(a,oblig){
           int i=fst(a),cost=cnt(eligible[i]);
           if(!cost)return;
           if(cost<best){best=cost;x=i;}
       }
       Row pivot=0;
       if(best>1){
           int counts[256]{};
           for(int i=0;i<N;i++)EACH(s,eligible[i]&(bit(i)-1)){
               int j=fst(s);
               EACH(h,z.live&where[i]&where[j])++counts[low(h)];
           }
           EACH(h,z.live){
               int i=low(h),cost=counts[i];
               if(!cost)return;
               if(cost<best){best=cost;pivot=Row(1)<<i;x=-1;}
           }
       }
       if(x>=0)edges[x]=eligible[x];
       else for(int i=0;i<N;i++)if(where[i]&pivot)EACH(s,eligible[i]&(bit(i)-1))if(where[fst(s)]&pivot)edges[i]|=mask(s);
       for(int i=0;i<N;i++)EACH(s,edges[i]){
           int j=fst(s);
           eligible[i]^=bit(j);eligible[j]^=bit(i);
           Row hit=where[i]&where[j];
           State next=z;
           bool good=true;
           EACH(s,worst&~(bit(i)|bit(j))){
               if(!(next.near[fst(s)]&=~hit)){good=false;break;}
           }
           if(!good)continue;
           Row saved=ker.used;
           if(ker.extendAll(g,cur,i,j,N)){
               for(int k=0;k<dep;k++)next.solo[k]&=~hit;
               next.solo[dep]=hit&z.live;
               next.live&=~hit;
               cur[i]|=bit(j);cur[j]|=bit(i);
               dfs(dep+1,next,eligible);
               cur[i]^=bit(j);cur[j]^=bit(i);
           }
           ker.used=saved;
       }
   }
   void run(const Graph& bare,Mask F,Mask G,Linear& lin){
       ++passed;
       g=cur=bare;
       W=F|G;worst=priv=0;
       t=tot=0;
       for(int i=0;i<N;i++){
           if(!(W&bit(i))&&cnt(g[i])==4)worst|=bit(i);
           if(cnt(g[i])==2)priv|=bit(i);
           EACH(a,g[i]&(bit(i)-1)){
               int j=fst(a);Mask c=g[i]&g[j]&(bit(j)-1);
               if(!c)continue;
               Mask b=bit(i)|bit(j)|c;
               bases[t]=b;
               EACH(x,b)iss[fst(x)]|=bit(t);
               ++t;
           }
       }
       assert(t==T+2);
       lists(0,0,bit(t)-1);
       highest=max(highest,tot);
       worst|=priv;
       if(cnt(worst)>2*tot)return;
       EACH(a,worst)if(!where[fst(a)])return;
       if(!tot)return;
       ++rowpass;
       ker.orient(lin,g,N);
       ker.prepare(lin,g,N);
       int n_edges=0;
       State z{};
       for(int i=0;i<N;i++)z.live|=where[i];
       for(int i=0;i<N;i++){
           z.near[i]=where[i];
           Mask avail=(bit(i)-1)&~near(g,i);
           EACH(s,avail){
               int j=fst(s);
               if(!(where[i]&where[j])||!ker.check(g,i,j))continue;
               ++n_edges;
               options[i]|=bit(j);
               options[j]|=bit(i);
           }
       }
       edges+=n_edges;
       if(n_edges+3*(T+2)<5*(N-cnt(W))+H-M[N-cnt(W)]+6)return;
       ++full;
       ker.used={};
       dfs(0,z,options);
   }
};
void solve(const Graph& g,Mask F,Mask G,Linear& lin){
   Search().run(g,F,G,lin);
}
void split(const Graph& g,Mask fam,Mask used1,Mask used2,bool halves){
   for(Mask a=fam;;a=(a-1)&fam){
       Mask b=fam^a;
       int fresh=n;
       Mask F=used1|a,G=used2|b;
       if(fresh<N&&(F|G)&bit(n))++fresh;
       if((!halves||a<=b)&&cnt(F)<=3&&cnt(G)<=3){
           while(cnt(F)<3)F|=bit(fresh++);
           while(cnt(G)<3)G|=bit(fresh++);
           assert(fresh==N);
           Graph h=g;
           if(add(h,F)&&add(h,G)){
               ++built;
               Linear lin;
               if(lin.reduce(h,N))solve(h,F,G,lin);
           }
       }
       if(!a)break;
   }
}
// Restore the two missing bases. The high flag permits one
// threefold ray on their union. The shared flag allows them to
// intersect. Private slots in the reduced graph must be used.
void augment(const Graph& g){
    Mask t=bit(P)-1;
    auto mode=[&](int size,int shared,int high){
        if(size!=N)return;
        if(!shared&&!high)split(g,t,0,0,true);
        if(!shared&&high)for(int w=P+H;w<n;w++)split(g,t,bit(w),0,false);
        if(shared&&!high)split(g,t,bit(n),bit(n),true);
        if(shared&&high)EACH(v,t)split(g,t^mask(v),mask(v),mask(v),true);
    };
    mode(n+6-P,0,0);
    mode(n+5-P,0,1);
    mode(n+5-P,1,0);
    mode(n+5-P,1,1);
}

void test(const Node& z){
    assert(z.used==n);
    ++diagrams;
    Graph h{};
    for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(z.rays[i]&z.rays[j]){
        h[i]|=bit(j);h[j]|=bit(i);
    }
    if(!Linear().reduce(h,n))return;
    ++signs;
    augment(h);
}


// When one base contains two private rays, two marked dummy
// vertices encode the private multiplicity as a neighbour count.
G key3(const Node& z){
    if(!dbl)return key(z.g,T,mark);
    G g=z.g;g[T]=mark;g[T+1]=1;
    for(U t=mark;t;t&=t-1)g[fst(t)]|=bit(T);
    g[0]|=bit(T+1);
    return key(g,T+2,3*bit(T));
}
void ordinary(const Node& z){
    ++nodes;
    U a=z.available(T);
    if(!a){
        if(leaf.size()==2000000)leaf.clear();
        if(leaf.insert(key3(z)).second)test(z);
        return;
    }
    int best=-1,score=10000;
    U cand=0;
    for(U t=a;t;t&=t-1){
        int i=fst(t);
        U c=z.far(i)&a;
        if(cnt(c)<z.room[i])return;
        int cost=100*(cnt(c)-z.room[i])-10*(z.g[i]!=0)-5*bool(bit(i)&mark)-z.room[i];
        if(cost<score){score=cost;best=i;cand=c;}
    }
    if(z.used<n-6){
        if(partial.size()>=750000)partial.clear();
        if(!partial.insert(key3(z)).second)return;
    }
    auto fill=[&](auto&& self,const Node& r,U c)->void{
        if(!r.room[best]){ordinary(r);return;}
        bool isolated=false;
        while(cnt(c)>=r.room[best]){
            int j=fst(c);
            c^=bit(j);
            if(!r.g[j]&&!(mark&bit(j))&&exchange(isolated,true))continue;
            Node o=r;
            o.add(bit(best)|bit(j));
            self(self,o,c&o.far(best));
        }
    };
    fill(fill,z,cand);
}
void highs(const Node& z){
    if(!start.insert(key3(z)).second)return;
    if(z.used==P+H){partial.clear();ordinary(z);return;}
    auto fill=[&](auto&& self,U a,U t,int left)->void{
        if(left==0){Node o=z;o.add(a);highs(o);return;}
        bool isolated=false;
        while(cnt(t)>=left){
            int i=fst(t);
            t^=bit(i);
            if(!z.g[i]&&!(mark&bit(i))&&exchange(isolated,true))continue;
            self(self,a|bit(i),t&z.far(i),left-1);
        }
    };
    U avail=z.available(T);
    if(P+H==3){
        avail&=~mark;
        for(int i=0;i<T;i++)if(z.g[i])avail&=~bit(i);
    }
    fill(fill,0,avail,3);
}

int main(int argc,char** argv){
    assert(argc==6);
    T=stoi(argv[1]);P=stoi(argv[2]);H=stoi(argv[3]);dbl=stoi(argv[4]);N=stoi(argv[5]);
    assert((T==17||T==18)&&(N==29||N==30));
    assert(P+H>=3&&!((3*T+P-H)&1)&&(!dbl||P>=2&&P+H>3));
    n=(3*T+P-H)/2;assert(n<=28);
    Node z;
    mark=bit(P-dbl)-1;
    for(int i=0;i<P-dbl;i++)z.add(bit(i));
    if(dbl)z.add(1);
    highs(z);
    cout<<N<<' '<<P<<' '<<H<<' '<<dbl<<" | "<<diagrams<<' '<<signs
        <<" | "<<built<<' '<<passed<<' '<<rowpass<<' '<<full
        <<" | "<<search_nodes<<' '<<terminal<<' '<<leftov<<' '<<highest<<endl;
    assert(!leftov);
}
