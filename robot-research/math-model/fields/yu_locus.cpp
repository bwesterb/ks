// Connected components on the 468 positions of 049zo.
// GNU C++20 supplies the bitset iteration methods.
#define KS_COORDINATES_ONLY
#include "yu_positions.hpp"
#include <bitset>
constexpr int width=512;
using B=bitset<width>;
#define scan(v,s) for(int v=(s)._Find_first();v<width;v=(s)._Find_next(v))
B universe,neighbors[width],coverOne[width];
vector<pair<int,int>> tri[width];
int degreeNeed[width];
int total;
m labelset;
B avoid[width];
void readyW(){
 init();
 int r;cin>>r;assert(r==88);
 for(int i=0;i<r;++i)for(int j=0;j<3;++j){
   V v;cin>>v[0]>>v[1]>>v[2];
   assert(cin&&v==normalize(v));
   put(v);
 }
 r=coord.size();
 for(int d=25;d<r;++d)each(i,coord[d].support)cross_at(d,i);
 total=coord.size();assert(total==493);
 for(int d=25;d<total;++d)ready(d);
 assert(int(coord.size())==total);
}
// Delete vertices unable to meet the degree or basis condition.
// Omit an edge causing the nineteen-position exception and forbid
// simultaneous membership of its two endpoints in the branch.
void readySubset(m P){
 universe.reset();
 labelset=P;
 for(int v=25;v<total;++v){
    coverOne[v].reset();tri[v].clear();neighbors[v].reset();avoid[v].reset();
 }
 for(auto [a,b,c]:ck)if((m(c)&P)==m(c)){
     avoid[a].set(b);avoid[b].set(a);
 }
 for(int v=25;v<total;++v){
    degreeNeed[v]=max(1,3-popcount(coord[v].support&P));
    for(int u=25;u<v;++u)if(!avoid[v].test(u)&&!dot(coord[v].v,coord[u].v)){
       neighbors[v].set(u);neighbors[u].set(v);
       if(coord[v].support&coord[u].support&P){coverOne[v].set(u);coverOne[u].set(v);}
       B common=neighbors[u]&neighbors[v];
       scan(w,common){
         tri[v].push_back({w,u});tri[u].push_back({w,v});tri[w].push_back({u,v});
       }
    }
    universe.set(v);
 }
 B drop;
 do{
   drop.reset();
   scan(v,universe){
      bool cover=(coverOne[v]&universe).any();
      for(auto [i,j]:tri[v])if(universe.test(i)&&universe.test(j))cover=true;
      if(!cover||int((neighbors[v]&universe).count())<degreeNeed[v])drop.set(v);
   }
   universe&=~drop;
 }while(drop.any());

}
int limit=18,seq[18];
long long visited,counts[19];

m hit[25];
constexpr m maskBody=4095;
m at[18],att[18],nb[18],allRows[64],allP[64],rows[64],relevant[64];
int nr,Nr;
int loc[width];

m survive;
// 'possible' records old choices still compatible with the path.
// Drop choices already covered by an earlier selection.
void extend_rows(int r,m chosen,m allowed,m possible){
 possible&=~survive;if(!possible)return;
 while(r<nr&&(chosen&rows[r]))++r;
 if(r==nr){survive|=possible;return;}
 if(possible&relevant[r])extend_rows(r+1,chosen,allowed,possible&relevant[r]);
 each(i,rows[r]&allowed) {
    if(!(possible&~survive&~att[i]))continue;
    extend_rows(r+1,chosen|bit(i),allowed&~nb[i],possible&~att[i]);
 }
}
m loss_at(int n,m R){
 nr=0;
 for(int i=0;i<n;++i){
    m f=0;each(z,at[i]&R)f|=hit[z];
    att[i]=f;
 }
 for(int i=0;i<Nr;++i){
    m a=allP[i];
    if(a&&!(a&R))continue;
    relevant[nr]=a?hit[countr_zero(a)]:0;
    rows[nr++]=allRows[i];
 }
 survive=0;extend_rows(0,0,bit(n)-1,maskBody);
 return maskBody&~survive;
}

constexpr int INF=100;
int package[4096],oldPerm[24][12];
vector<int> stable;

// Gather all bases meeting this connected set and compute its losses.
void record(int n){
 ++counts[n];
 Nr=0;
 for(int i=0;i<n;++i)loc[seq[i]]=i;
 for(int i=0;i<n;++i){
    int v=seq[i];
    at[i]=coord[v].support&labelset;
    nb[i]=0;
    scan(w,neighbors[v])if(loc[w]>=0){
       int j=loc[w];nb[i]|=bit(j);
       if(i>j&&(at[i]&at[j])){
          assert(Nr<64&&has_single_bit(at[i]&at[j]));
          allRows[Nr]=bit(i)|bit(j);
          allP[Nr++]=at[i]&at[j];
       }
    }
    for(auto [w,u]:tri[v]){
       if(loc[w]<0||loc[u]<0||v<=w||v<=u)continue;
       assert(Nr<64);
       allRows[Nr]=bit(i)|bit(loc[w])|bit(loc[u]);allP[Nr++]=0;
    }
 }
 m loss=loss_at(n,labelset);

 if(loss&&n<package[loss])for(int j:stable){
    m r=0;each(i,loss)r|=bit(oldPerm[j][i]);
    package[r]=min(package[r],n);
 }
 for(int i=0;i<n;++i)loc[seq[i]]=-1;
}
// Minimum total cost for every union of loss masks.
int cover(){
 int cost[4096];fill_n(cost,4096,INF);cost[0]=0;
 int cap=0;
 for(int i=1;i<4096;++i)if(package[i]<INF){
    for(int j=4095;j>=0;--j)if(cost[j]+package[i]<=limit){
       cost[i|j]=min(cost[i|j],cost[j]+package[i]);
       cap=max(cap,popcount(m(i|j)));
    }
 }
 return cap;
}
void permute(){
 fill_n(loc,width,-1);
 for(int i=0;i<24;++i)each(j,seeds[i])hit[j]|=bit(i);
 for(int j=0;j<24;++j)for(int i=0;i<12;++i){
   m r=0;each(p,seeds[i])r|=bit(perm25[j][p]);
   oldPerm[j][i]=find(seeds,seeds+12,r)-seeds;
   assert(oldPerm[j][i]<12);
 }
}

// Branch on the first new member of a necessary set. If no demand
// remains, record the partial set and try every connected enlargement.
void enumerate(int n,B selected,B banned,B frontier){
 ++visited;

 B options;
 int best=999;
 int spare=limit-n;
 for(int k=0;k<n;++k){
    int v=seq[k];
    int need=degreeNeed[v]-int((neighbors[v]&selected).count());
    bool covered=(coverOne[v]&selected).any();
    for(auto[i,j]:tri[v])if(selected.test(i)&&selected.test(j))covered=true;
    if(covered&&need<=0)continue;
    if(!spare||need>spare)return;
    B can=neighbors[v]&frontier;
    if(int(can.count())<need)return;
    if(!covered){
      B possible=coverOne[v];
      for(auto[i,j]:tri[v]){
         if(banned.test(i)||banned.test(j))continue;
         if(spare==1&&!selected.test(i)&&!selected.test(j))continue;
         possible.set(i);possible.set(j);
      }
      can&=possible;
      if(!can.any())return;
    }
    int cost=can.count();if(cost<best){best=cost;options=can;}
 }
 if(best==999){
    record(n);
    if(!spare)return;
    options=frontier;
 }
 scan(v,options){
    seq[n]=v;selected.set(v);frontier.reset(v);
    B nextBanned=banned|avoid[v];
    enumerate(n+1,selected,nextBanned,(frontier|neighbors[v])&~selected&~nextBanned);
    selected.reset(v);banned.set(v);
 }
}
int main(int argc,char**argv){
 readyW();permute();
 int x;
 while(cin>>x){
    m P=Y|(m(x)<<13);
    int c=popcount(P&C);
    limit=18-c;
    if(argc>1&&c>atoi(argv[1]))continue;
    if(argc>2&&c<atoi(argv[2]))continue;
    readySubset(P);
    stable.clear();fill_n(package,4096,INF);
    for(int j=0;j<24;++j){
       m z=0;each(v,P)z|=bit(perm25[j][v]);
       if(z==P)stable.push_back(j);
    }
    fill_n(counts,19,0);
    B banned=~universe;
    long long t=visited;
    for(int d=25;d<total;++d){
       if(banned.test(d))continue;
       B selected;selected.set(d);seq[0]=d;
       B next=banned|avoid[d];
       enumerate(1,selected,next,neighbors[d]&~next);
       for(int j:stable)banned.set(coord[d].image[j]);
    }
    int reach=cover();assert(reach<12);
    cout<<reach<<" "<<x<<" "<<c<<" "<<universe.count()<<" "<<(visited-t);
    for(int i=2;i<=limit;++i)cout<<" "<<counts[i];cout<<endl;

 }
}
