// Support assignment search of 049zd. Input comprises the label tables
// from yu_closed.py, followed by the outside graph6 words.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <string>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using m=uint32_t;
constexpr m bit(int i){return m(1)<<i;}
#define each(i,S) for(m _##i=(S); _##i; _##i&=_##i-1) if(int i=countr_zero(_##i); true)
constexpr int N=15;
int n;
m full,adj[N],eligible[N],tri,deg1,deg2;
m F[12];int nf;
void read(const string& s){
 n=s[0]-63;assert(0<n&&n<=14);
 full=bit(n)-1;tri=deg1=deg2=nf=0;
 fill_n(adj,n,0);fill_n(eligible,n,0);
 int t=0;
 for(int j=1;j<n;++j)for(int i=0;i<j;++i,t++)if((s[1+t/6]-63)&bit(5-t%6)){
    each(k,adj[i]&adj[j]){
       assert(nf<12);F[nf]=bit(i)|bit(j)|bit(k);
       tri|=F[nf++];
    }
    adj[i]|=bit(j);adj[j]|=bit(i);
 }
 for(int i=0;i<n;++i){
    int d=popcount(adj[i]);
    if(d==1)deg1|=bit(i);
    if(d==2)deg2|=bit(i);
    each(j,adj[i])if(!(adj[i]&adj[j]))eligible[i]|=bit(j);
 }
}

vector<m> indep;
// A matched pair has one end in each mask. The end in pairA
// names that role, and partner[b] is its bit for b in pairB.
m pairA,pairB,partner[N];
uint64_t serial,stamp[1<<N];
void sets(m x,m left){
    if(!left){
        for(int i=0;i<nf;++i)if(!(F[i]&x))return;
        indep.push_back(x);
        return;
    }
    int t=countr_zero(left);
    m r=left^bit(t);
    sets(x,r);
    sets(x|bit(t),r&~adj[t]);
}
m proj(m y){
    each(i,pairB&y)y|=partner[i];
    return y&~pairB;
}

constexpr m NG=25,Q24=bit(24)-1,NONE=bit(25),POLES=NONE-1;
m valid[26][3],occ[26];
struct Pole{int x,y,z,c;};
Pole L[26];
m cmp[N][N];
// Remaining roles, still-compatible old choices, positive roles.
struct Open{m un,left,p;};
using Dom=array<m,N>;
vector<Open> lists[N+1];
int state[N];
long long nodes,leaves;
long long tally[16][16][4];
m need[10];int nr;
void init(){
  for(int i=0;i<25;++i)cin>>L[i].x>>L[i].y>>L[i].z>>L[i].c>>occ[i];
  assert(cin);
  for(int i=0;i<=25;++i)for(int j=0;j<=25;++j){
     auto[a,b,c,t]=L[i];auto[x,y,z,u]=L[j];

     valid[i][0]|=bit(j);
     if(i==j&&i!=25)continue;
     valid[i][1]|=bit(j);
     if(i==25||j==25||a*x+b*y+c*z)valid[i][2]|=bit(j);
  }
}
m fans[2][4096][2];
m canF[26][26],touch[N];

using Triple=array<int,3>;
struct Link{int type;Triple A,B;};
struct Target{m a,b,c;};
vector<Target> across[3][25][25][25];
vector<Link> rel[10];
int orig[10];
// A fully assigned triangle restricts three roles of each triangle
// sharing a vertex or joined by an edge.
bool cross_filter(const Link& L,const Dom& D,Dom& R){
    int i=L.B[0],j=L.B[1],k=L.B[2];
    auto& T=across[L.type][state[L.A[0]]][state[L.A[1]]][state[L.A[2]]];
    m a=0,b=0,c=0;
    for(auto g:T)if((g.a&D[i])&&(g.b&D[j])&&(g.c&D[k])){a|=g.a;b|=g.b;c|=g.c;}
    if(!a)return false;
    R[i]&=a;R[j]&=b;R[k]&=c;
    return true;
}
void links(){
    auto label=[](int x){return pairB&bit(x)?int(countr_zero(partner[x])):x;};
    auto order=[&](m t,int i){Triple M={label(i),0,0};int j=1;each(k,t^bit(i))M[j++]=label(k);return M;};
    for(int i=0;i<nr;++i){
        rel[i].clear();
        m A=F[orig[i]];
        for(int j=0;j<nr;++j)if(i!=j){
           m B=F[orig[j]];
           if(A&B){
               int a=countr_zero(A&B);
               rel[i].push_back({0,order(A,a),order(B,a)});
           }else{
               each(a,A)each(b,B&adj[a]){
                  int type=label(a)==label(b)?2:1;
                  rel[i].push_back({type,order(A,a),order(B,b)});
               }
           }
        }
    }
}

void prepare(){
 int r;cin>>r;assert(r==506);
 while(r--){
    int a,b,c;cin>>a>>b>>c;
    canF[a][b]|=bit(c);canF[b][a]|=bit(c);
    canF[a][c]|=bit(b);canF[c][a]|=bit(b);
    canF[b][c]|=bit(a);canF[c][b]|=bit(a);
 }
 cin>>r;assert(r>0);
 while(r--){
    int t,a,b,c,d,e,f;cin>>t>>a>>b>>c>>d>>e>>f;
    for(int i=0;i<2;++i){
       across[t][a][b][c].push_back({bit(d),bit(e),bit(f)});
       across[t][a][b][c].push_back({bit(d),bit(f),bit(e)});
       swap(b,c);
    }
 }
 for(int half=0;half<2;++half){
    for(int A=0;A<4096;++A){
       m x=A<<(12*half);
       for(int a=0;a<26;++a){
          if(!(occ[a]&x))fans[half][A][1]|=bit(a);
          if(!(~occ[a]&x))fans[half][A][0]|=bit(a);
       }
    }
 }
}
// Labels eliminating all remaining choices by the signed row test.
m one(m left,int positive){
    return fans[0][left&4095][positive]&fans[1][left>>12][positive];
}

#include "squared_intervals.hpp"
cosine::Test test_geometric;
long long interval_count;
bool geometric(){
    m used=0;
    for(int i=0;i<n;++i)if(pairB&bit(i))state[i]=state[countr_zero(partner[i])];
    for(int i=0;i<n;++i)if(state[i]>=13&&state[i]!=25)used|=bit(state[i]);
    if(popcount(used)+n>18)return false;
    m g[31]{};
    int u[25],h=13;
    for(int i=0;i<13;++i)u[i]=i;
    each(v,used)u[v]=h++;
    m old=(bit(13)-1)|used;
    each(i,old)each(j,old)if(!(valid[i][2]&bit(j))&&i!=j)g[u[i]]|=bit(u[j]);
    for(int i=0;i<n;++i){
        g[h+i]=adj[i]<<h;
        if(state[i]!=25){
           int t=u[state[i]];
           g[h+i]|=bit(t);g[t]|=bit(h+i);
        }
    }
    ++interval_count;
    if(test_geometric.refuted(h+n,g,1))return false;
    cout<<"HIT "<<n<<" "<<h<<" "<<pairA<<" "<<pairB;
    for(int i=0;i<n;++i)cout<<" "<<adj[i]<<","<<state[i];
    cout<<endl;
    return true;
}

// Constraint from assigning the last two unassigned variables in a row.
// If both are negative, after satisfying the rest, the remaining old
// choices must all hit one of the two assigned supports.
#include <unordered_map>
unordered_map<m,array<m,26>> cache;
const array<m,26>& restrict2(m left,bool x,bool y){
   auto [it,inserted]=cache.try_emplace(left|(m(x)<<24)|(m(y)<<25));
   if(inserted){
       auto& r=it->second;
       for(int a=0;a<26;++a)r[a]=one(left&(x?occ[a]:~occ[a]),y);
   }
   return it->second;
}
bool replay2(Open r,Dom& E){
   int i=countr_zero(r.un),j=countr_zero(r.un^bit(i));
   if(popcount(E[i])>popcount(E[j]))swap(i,j);
   auto& lim=restrict2(r.left,r.p&bit(i),r.p&bit(j));
   m x=0,y=0;
   each(a,E[i]){
      m d=lim[a]&E[j]&valid[a][cmp[i][j]];
      if(d){x|=bit(a);y|=d;}
   }
   E[i]=x;E[j]=y;
   return x;
}

m fixers[26];
int orbit[24][26];
unordered_map<m,m> orbit_cache;
void symmetries(){
 for(int i=0;i<24;i++)for(int x=0;x<26;x++){
    int y=x;
    if(x<25)cin>>y;
    orbit[i][x]=y;
    if(x==y)fixers[x]|=bit(i);
 }
 assert(cin);
}
m representatives(m group){
 auto[it,fresh]=orbit_cache.try_emplace(group);
 if(fresh){
    m r=0;
    for(int x=0;x<26;++x){
       bool ok=true;
       each(i,group)if(orbit[i][x]<x){ok=false;break;}
       if(ok)r|=bit(x);
    }
    it->second=r;
 }
 return it->second;
}

#ifdef KS_SILENT
#include "yu_silent.inc"
constexpr int limit=17;
#else
constexpr int limit=18;
#endif

// One label per orbit of the subgroup fixing all assigned labels.
bool solve(int h,m todo,Dom D,m group,m cs=0){
 ++nodes;

#ifdef KS_SILENT
 m fixed=0;
 for(int i=0;i<n;++i)if(((pairA|deg2)&~pairB&bit(i))&&D[i]==NONE)fixed|=bit(i);
 if(!enough(fixed,min(14-n,18-n-popcount(cs))))return false;
 if(!todo){++leaves;return single_possible(cs);}

#else
 if(!todo){++leaves;return geometric();}
#endif

 int x=-1,best=999;
 int marks[N]{};
 for(auto& row:lists[h]){
    int w=1<<(14-popcount(row.un));
    each(i,row.un)marks[i]+=w;
 }
 each(i,todo){
    int q=16*popcount(D[i])-(marks[i]>>10);
    each(f,touch[i])q-=60*(4-popcount(need[f]&todo));
    if(x<0||q<best){best=q;x=i;}
 }
 m z=todo^bit(x),eligible=D[x]&representatives(group);
 each(a,eligible){
    auto E=D;E[x]=bit(a);
    m seen=cs|((a>=13&&a!=25)?bit(a):0);
    if(popcount(seen)+n>limit)continue;
    m allowed=popcount(seen)+n==limit?(seen|NONE|(bit(13)-1)):~m(0);
    bool ok=true;
    each(j,z)if(!(E[j]&=allowed&valid[a][cmp[x][j]])){ok=false;break;}
    if(!ok)continue;
    state[x]=a;
    each(f,touch[x]){
       m R=need[f]^bit(x);
       if(has_single_bit(R&z)){
          int j=countr_zero(R&z),i=countr_zero(R&~z);

#ifdef KS_SILENT
          if(a!=25&&state[i]!=25&&!(E[j]&=(NONE|canF[a][state[i]]))){ok=false;break;}
#else
if(!(E[j]&=canF[a][state[i]])){ok=false;break;}
#endif

       }else if(!(R&z)){
          for(auto& L:rel[f])if(!cross_filter(L,E,E)){ok=false;break;}
          if(!ok)break;
       }
    }
    if(!ok)continue;
    auto& next=lists[h+1];next.clear();
    for(auto row:lists[h]){
       if(row.un&bit(x)){
          row.un^=bit(x);
          row.left&=row.p&bit(x)?occ[a]:~occ[a];
          if(!row.left)continue;
          if(!row.un){ok=false;break;}
          if(popcount(row.un)==2&&!replay2(row,E)){ok=false;break;}
          if(has_single_bit(row.un)){
             int i=countr_zero(row.un);
             if(!(E[i]&=one(row.left,!!(row.un&row.p)))){ok=false;break;}
             continue;
          }
       }
       next.push_back(row);
    }
    if(!ok)continue;
    state[x]=a;
    if(solve(h+1,z,E,group&fixers[a],seen))return true;
 }
 return false;
}
void certify(int k,m U){
    auto &count=tally[nf][k];

    m opt=tri&~(deg2|pairA|pairB);
    ++serial;
    auto& R=lists[0];R.clear();
    for(m s:indep){
       m A=pairA&~proj(s),B=proj(s&tri)&~U;
       if(!A&&popcount(B)<=2)return;

#ifndef KS_SILENT
       if(!B&&popcount(A)<=1)return;
#endif

       if(stamp[A|B]==serial){
          bool old=false;
          for(auto r:R)if(r.un==(A|B)&&r.p==A){old=true;break;}
          if(old)continue;
       }
       stamp[A|B]=serial;
       R.push_back({A|B,Q24,A});
    }
    ++count[1];
    sort(R.begin(),R.end(),[](auto& a,auto& b){return popcount(a.un)<popcount(b.un);});
    int j=0;
    for(auto r:R){
        bool ok=true;
        for(int t=0;t<j;++t)if(!(R[t].un&~r.un)&&!(R[t].un&(R[t].p^r.p))){ok=false;break;}
        if(ok)R[j++]=r;
    }
    R.resize(j);
    Dom D{};
    m all=full&~(pairB|U);
    m span[N]{};
    each(i,all)span[i]=bit(i);
    each(i,pairB)span[countr_zero(partner[i])]|=bit(i);
    each(i,all){

#ifdef KS_SILENT
        D[i]=POLES|NONE;
#else
        D[i]=POLES|(opt&bit(i)?NONE:0);
#endif

        m A=0;each(j,span[i])A|=adj[j];
        each(j,all){
            m B=0;each(a,span[j])B|=adj[a];
            cmp[i][j]=(A&span[j])?2:(A&B)?1:0;
        }
    }
    nr=0;assert(nf<=10);
    fill_n(touch,N,0);
    for(int i=0;i<nf;++i)if(!(F[i]&U)){
        orig[nr]=i;need[nr]=proj(F[i]);assert(popcount(need[nr])==3);

#ifdef KS_SILENT
        each(v,need[nr])touch[v]|=bit(nr);
#else
        each(v,need[nr]){D[v]&=POLES;touch[v]|=bit(nr);}
#endif

        ++nr;
    }

#ifdef KS_SILENT
    for(int i=0;i<nr;++i)rel[i].clear();
    for(auto r:R)if(has_single_bit(r.un))D[countr_zero(r.un)]=NONE;
#else
    links();each(i,U)state[i]=25;
#endif

    auto prev=nodes;
    if(solve(0,all,D,Q24))++count[2];
    count[3]+=nodes-prev;
}
// Enumerate the sets U. Each u must be the unique member of U
// in one of the triangles.
void test(int k){
    auto &count=tally[nf][k];
    ++count[0];
    m opt=tri&~(deg2|pairA|pairB);

#ifdef KS_SILENT
    certify(k,0);
#else
    if(!nf){certify(k,0);return;}
    for(m U=opt;;U=(U-1)&opt){
       m essential=0;
       for(int i=0;i<nf;++i){
          m A=F[i]&U;

          if(has_single_bit(A))essential|=A;
       }
       if(essential==U)certify(k,U);
       if(!U)break;
    }
#endif

}
void go(m left,int k){
    if(!left){test(k);return;}
    int x=countr_zero((left&~tri)?(left&~tri):left);
    m r=left^bit(x);
    if(tri&bit(x))go(r,k);
    each(j,eligible[x]&r){
       pairA^=bit(x);pairB^=bit(j);partner[j]=bit(x);
       go(r^bit(j),k+1);
       pairA^=bit(x);pairB^=bit(j);
    }
}

int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);init();prepare();symmetries();
#ifdef KS_SILENT
 oldblock();
#endif
 string s;int it=0;
 while(cin>>s){
    ++it;
    if(it%200000==0)cerr<<it<<" "<<nodes<<" "<<interval_count<<endl;
    read(s);

#ifdef KS_SILENT
    assert(n<=13);
#endif
    if(deg1)continue;

    indep.clear();
    sets(0,full);
    go(full,0);
 }
 for(int i=0;i<14;++i){
   for(int j=0;j<12;++j)if(tally[i][j][0]){
      cout<<i<<" "<<j;
      for(auto x:tally[i][j])cout<<" "<<x;
      cout<<endl;
   }
 }
 cout<<"nodes "<<nodes<<" leaves "<<leaves<<" interval "<<interval_count<<endl;
}
