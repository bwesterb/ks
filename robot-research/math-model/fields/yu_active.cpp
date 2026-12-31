// Support and simultaneous omission tests for active generated rays.
#include "yu_positions.hpp"
#include <cmath>

long long tested[2],invalid[2];
int maxPairs[2][13];
bool allowed[25][25][25];
bool deletion=false;

// Discriminant of a triangle with three known labels.
bool rational(int i,int j,int k){
    auto a=coord[i].v,b=coord[j].v,c=coord[k].v;
    W ab=dot(a,b),bc=dot(b,c),ca=dot(c,a);
    if(!ab||!bc||!ca||i==j||j==k||k==i)return false;
    W disc=dot(a,a)*dot(b,b)*dot(c,c)-dot(a,a)*bc*bc-dot(b,b)*ca*ca-dot(c,c)*ab*ab-2*ab*bc*ca;
    if(disc<0)return false;
    W v=sqrtl((long double)disc);
    while(v*v>disc)--v;
    while((v+1)*(v+1)<=disc)++v;
    return v*v==disc;
}
bool tri_check(){
    for(int t=0;t<nt;++t){
       int a[3];int b=0;
       each(i,T[t])if(pos[i]<0&&support[i])a[b++]=countr_zero(support[i]);
       if(b==3&&!allowed[a[0]][a[1]][a[2]])return false;
       if(b==2){
          each(i,T[t])if(pos[i]<0&&!support[i])each(j,adj[i])if(pos[j]>=0&&!rational(a[0],a[1],pos[j]))return false;
       }
    }
    return true;
}
struct Pick{m chosen,missed;};
vector<Pick> picks;
vector<pair<int,int>> me;
void options(){
    me.clear();picks.clear();
    for(int i=0;i<n;++i)each(j,M[i]&(bit(i)-1))me.emplace_back(i,j);
    for(m v=full;;--v){
       bool good=true;
       each(i,v)if(adj[i]&v){good=false;break;}
       if(good)for(int j=0;j<nt;++j)if(!(v&T[j])){good=false;break;}
       if(good){
          m missed=0;
          for(int i=0;i<int(me.size());++i)if(!(v&(bit(me[i].first)|bit(me[i].second))))missed|=bit(i);
          picks.push_back({v,missed});
       }
       if(!v)break;
    }
}
m hit[25],unit=bit(24)-1;

void terminal(m req,m ban){
    if(deletion&&popcount(req)>4)return;
    if(!tri_check())return;
    ++attempted;
    if(popcount(req)>=4)for(auto [a,b,c]:ck)if((req&c)==m(c)&&
       find(pos,pos+n,a)!=pos+n&&find(pos,pos+n,b)!=pos+n){++skipped;return;}
    int r=popcount(req);
    int group=generated==n;
    ++tested[group];
    m palette=Z&~ban;
    m sm[Kmax]{},mm[32];
    for(int i=0;i<n;++i)each(j,support[i])sm[i]|=hit[j];
    for(int i=0;i<int(me.size());++i){
       auto [a,b]=me[i];m z=support[a]&support[b];assert(has_single_bit(z));
       mm[i]=hit[countr_zero(z)];
    }
    m all=0,miss[Kmax]{},pairOK[Kmax]{};
    for(auto [v,t]:picks){
       m ok=unit;
       each(i,t)ok&=mm[i];
       each(i,v)ok&=~sm[i];
       if(!ok)continue;
       all|=ok;
       each(i,full^v){miss[i]|=ok;pairOK[i]|=full^v;}
    }
    int forced=0;
    for(int i=0;i<n;++i)if(!miss[i])++forced;
    each(i,palette)if(!(all&~hit[i]))++forced;
    if(!all||forced){++invalid[group];return;}
    if(r>6)return;
    int pairs[13]{};
    // hit[p] is the mask of old choices selecting p. If all survive,
    // each pair of old labels can already be omitted.
    if(all!=unit)each(i,palette)each(j,palette&(bit(i)-1)){
       if(!(all&~hit[i]&~hit[j]))++pairs[r+popcount((bit(i)|bit(j))&C&~req)];
    }
    for(int i=0;i<n;++i){
       pairs[r]+=popcount((bit(i)-1)&~pairOK[i]);
       each(j,palette)if(!(miss[i]&~hit[j]))++pairs[r+!!(bit(j)&C&~req)];
    }
    for(int j=1;j<=6;++j){
       pairs[j]+=pairs[j-1];maxPairs[group][j]=max(maxPairs[group][j],pairs[j]);
    }
}

// Where the active slots alone do not place one another, still try
// every permitted choice of the remaining zero or single supports.
m forbidden[25];
void loose(int h,m done,m req,m ban,bool sym){
    if(h==n){terminal(req,ban);return;}
    int v=order[h];
    pos[v]=-1;
    if(kind[v]==0){
       support[v]=0;loose(h+1,done|bit(v),req,ban,sym);return;
    }
    assert(kind[v]==1&&generated<n);
    m options=sym?(bit(0)|bit(1)|bit(4)|bit(13)):Z;
    options&=~ban;
    each(j,done){
       if(M[v]&bit(j))options&=support[j];
       else if(adj[v]&bit(j)){
          options&=~support[j];
          each(p,support[j])options&=~forbidden[p];
       }else if(adj[v]&adj[j])options&=~support[j];
    }
    each(p,options){
       support[v]=bit(p);
       loose(h+1,done|bit(v),req|(C&bit(p)),ban,false);
    }
}
bool core=false;
m covered;
bool use_pattern(){
   covered=0;
   for(int i=0;i<n;++i)covered|=M[i];
   for(int i=0;i<nt;++i)covered|=T[i];
   if(deletion&&n==8){
      if(popcount(covered)!=7)return false;
   }else if(core&&n==7){
      if(popcount(covered)!=6)return false;
   }else if(covered!=full)return false;
   options();
   return true;
}
bool use_types(){
   if(deletion){
      if(n==7)return generated==1||generated==2||generated==3||generated==5||generated==6;
      if(generated<n)return false;
      // Try generation using only the seven active positions.
      m done=0;
      for(;;){
         m last=done;
         each(i,covered^done)if(popcount(adj[i]&done)+kind[i]>=2)done|=bit(i);
         if(done==last)break;
      }
      if(done&&popcount(done)!=4)return false;
      each(i,covered)if(popcount(adj[i])+kind[i]<3)return false;
      return true;
   }
   if(!core)return true;
   // For the first two tests a nonempty proper subset of the six
   // active vertices is placed, or the seventh vertex is needed.
   if(n==6)return generated>0&&generated<n;
   if(generated<n)return false;
   if(n==7){
       each(i,covered)if(kind[i]==2)return false;
       return true;
   }
   assert(n==8);
   for(int i=0;i<n;++i)if(kind[i]+popcount(adj[i])<3)return false;
   return true;
}
bool affordable(m req){
   if(deletion)return popcount(req)<=4;
   if(core&&n==7)return popcount(req)<=5;
   return popcount(req)+n<=18;
}
void finish(m done,m req,m ban){loose(generated,done,req,ban,!generated);}

int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    deletion=argc==3&&string(argv[2])=="--delete";
    core=argc==3&&string(argv[2])=="--core";
    assert(argc==2||deletion||core);
    n=atoi(argv[1]);assert(deletion?(7<=n&&n<=8):core?(6<=n&&n<=8):(3<=n&&n<=7));full=bit(n)-1;
    init();
    for(int i=0;i<25;++i)for(int j=0;j<25;++j)
       if(!dot(coord[i].v,coord[j].v))forbidden[i]|=bit(j);
    int q;cin>>q;assert(q==112);
    while(q--){
       int i,j,k;cin>>i>>j>>k;assert(cin);
       allowed[i][j][k]=allowed[i][k][j]=allowed[j][i][k]=true;
       allowed[j][k][i]=allowed[k][i][j]=allowed[k][j][i]=true;
    }
    for(int i=0;i<24;++i)each(j,seeds[i])hit[j]|=bit(i);
    string s;
    while(cin>>s)graphs(s);
    cout<<"patterns "<<structures<<" nodes "<<nodes<<" leaves "<<attempted<<" skip "<<skipped<<endl;
    for(int i=0;i<=1;++i){
       cout<<"all placed "<<i<<" tests "<<tested[i]<<" fail "<<invalid[i]<<" max";
       for(int j=4;j<=6;++j)cout<<" "<<maxPairs[i][j];
       cout<<endl;
       assert(!invalid[i]);
    }
}
