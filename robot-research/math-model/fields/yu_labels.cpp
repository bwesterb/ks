// Extend a generated set by at most eleven outside vertices.
// Uses signed rows as in 049zd, with an old palette supplied on input.
#include <algorithm>
#include <fstream>
#include <array>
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
 n=s[0]-63;assert(n>0&&n<=11);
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
// Name a matched role by its end in pairA. Each partner entry is a bit.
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

// Masks of roles and positions have at most 31 bits. A second kind of
// mask refers to up to 128 colourings of the old positions.
using bits=__uint128_t;
struct Hash{size_t operator()(bits n)const{return uint64_t(n)^uint64_t(n>>64)*0xa0761d6478bd642fULL;}};
constexpr int Blank=30;
constexpr m NONE=bit(Blank);
int count_old,extra,limit;
m start,banned,active_bits,palette;
bits occ[31],choices;
m valid[31][3],canF[31][31],touch[N];
int reqA,reqB;
m cmp[N][N];
struct Open{m un;bits left;m p;};
using Dom=array<m,N>;
vector<Open> lists[N+1];
int state[N];
long long nodes,leaves,unresolved,interval_count;
m need[10];int nr;
m fans[11][4096][2];

struct Vec{long long x,y,z;};
Vec L[31];
using I=__int128_t;
I dot(Vec u,Vec v){return I(u.x)*v.x+I(u.y)*v.y+I(u.z)*v.z;}
// Nonnegative discriminant of the supported-triangle equation.
bool possible(Vec p,Vec q,Vec r){
    I a=dot(p,q),b=dot(q,r),c=dot(r,p);
    if(!a||!b||!c)return false;
    I D=I(p.x)*(I(q.y)*r.z-I(q.z)*r.y)
       +I(p.y)*(I(q.z)*r.x-I(q.x)*r.z)
       +I(p.z)*(I(q.x)*r.y-I(q.y)*r.x);
    return D*D>=4*a*b*c;
}
void readvec(istream& f,Vec& v){f>>v.x>>v.y>>v.z;assert(f);}
bool setup(istream& f){
    int q;
    if(!(f>>extra))return false;
    f>>start>>banned>>q;
    assert(f&&3<=extra&&extra<=5&&0<q&&q<=128);
    assert(!(start&banned));
    count_old=25+extra;
    limit=18-extra;
    active_bits=bit(count_old)-bit(25);
    for(int i=25;i<count_old;++i)readvec(f,L[i]);
    palette=(bit(count_old)-1)&~banned;
    choices=q==128?~bits(0):(bits(1)<<q)-1;
    fill_n(occ,31,0);
    vector<m> S(q);
    for(int i=0;i<q;++i){
        f>>S[i];assert(f&&!(S[i]&~palette));
        each(v,S[i])occ[v]|=bits(1)<<i;
    }
    for(int i=0;i<31;++i){
       valid[i][0]=palette|NONE;
       valid[i][1]=valid[i][2]=NONE;
       each(j,palette)if(i!=j){
          valid[i][1]|=bit(j);
          if(i==Blank||dot(L[i],L[j]))valid[i][2]|=bit(j);
          else assert(!(occ[i]&occ[j]));
       }
       fill_n(canF[i],31,0);
    }
    reqA=1;reqB=2;
    each(i,palette){
       if(!occ[i])reqA=0;
       each(j,palette){
          if(!(choices&~(occ[i]|occ[j])))reqB=min(reqB,i==j?0:1);
          if(j>=i)continue;
          each(k,palette&(bit(j)-1)){
             if(!dot(L[i],L[j])&&!dot(L[j],L[k])&&!dot(L[k],L[i]))
                 assert((occ[i]|occ[j]|occ[k])==choices);
             if(possible(L[i],L[j],L[k])){
                canF[i][j]|=bit(k);canF[j][i]|=bit(k);
                canF[i][k]|=bit(j);canF[k][i]|=bit(j);
                canF[k][j]|=bit(i);canF[j][k]|=bit(i);
             }
          }
       }
    }
    for(int h=0;h<11;++h){
       fans[h][0][0]=fans[h][0][1]=palette|NONE;
       for(int a=1;a<4096;++a){
          int index=12*h+countr_zero(unsigned(a));
          m s=index<q?S[index]:0;
          fans[h][a][1]=fans[h][a&(a-1)][1]&~s;
          fans[h][a][0]=fans[h][a&(a-1)][0]&s;
       }
    }
    return true;
}
// Labels eliminating all remaining choices of a signed row.
m one(bits left,int positive){
    m r=~m(0);
    for(int i=0;i<11;++i)r&=fans[i][(left>>(12*i))&4095][positive];
    return r;
}
#include "squared_intervals.hpp"
cosine::Test test_geometric;
bool geometric(){
    m used=start|active_bits;
    for(int i=0;i<n;++i)if(pairB&bit(i))state[i]=state[countr_zero(partner[i])];
    for(int i=0;i<n;++i)if(state[i]>=13&&state[i]!=Blank)used|=bit(state[i]);
    if(popcount(used)+n>18)return false;
    m g[31]{};
    int u[31],h=13;
    for(int i=0;i<13;++i)u[i]=i;
    each(v,used)u[v]=h++;
    m old=(bit(13)-1)|used;
    each(i,old)each(j,old)if(!(valid[i][2]&bit(j))&&i!=j)g[u[i]]|=bit(u[j]);
    for(int i=0;i<n;++i){
        g[h+i]=adj[i]<<h;
        if(state[i]!=Blank){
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
unordered_map<bits,array<m,31>,Hash> cache[4];
const array<m,31>& restrict2(bits left,bool x,bool y){
   auto [it,inserted]=cache[x+2*y].try_emplace(left);
   if(inserted){
       auto& r=it->second;
       for(int a=0;a<31;++a)r[a]=one(left&(x?occ[a]:~occ[a]),y);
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

bool solve(int h,m todo,Dom D,m cs){
 ++nodes;

 if(!todo){++leaves;return geometric();}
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
 m z=todo^bit(x),eligible=D[x];
 each(a,eligible){
    auto E=D;E[x]=bit(a);
    m seen=cs|((a>=13&&a<25)?bit(a):0);
    if(popcount(seen)+n>limit)continue;
    m allowed=popcount(seen)+n==limit?(seen|NONE|active_bits|(bit(13)-1)):~m(0);
    bool ok=true;
    each(j,z)if(!(E[j]&=allowed&valid[a][cmp[x][j]])){ok=false;break;}
    if(!ok)continue;
    state[x]=a;
    each(f,touch[x]){
       m R=need[f]^bit(x);
       if(has_single_bit(R&z)){
          int j=countr_zero(R&z),i=countr_zero(R&~z);
          if(a!=Blank&&state[i]!=Blank&&!(E[j]&=(canF[a][state[i]]|NONE))){ok=false;break;}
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
    if(solve(h+1,z,E,seen))return true;
 }
 return false;
}
void certify(){

    m opt=tri&~(deg2|pairA|pairB);
    ++serial;
    auto& R=lists[0];R.clear();
    for(m s:indep){
       m A=pairA&~proj(s),B=proj(s&tri);
       if(!A&&popcount(B)<=reqB)return;
       if(!B&&popcount(A)<=reqA)return;
       if(stamp[A|B]==serial){
          bool old=false;
          for(auto r:R)if(r.un==(A|B)&&r.p==A){old=true;break;}
          if(old)continue;
       }
       stamp[A|B]=serial;
       R.push_back({A|B,choices,A});
    }

    sort(R.begin(),R.end(),[](auto& a,auto& b){return popcount(a.un)<popcount(b.un);});
    int j=0;
    for(auto r:R){
        bool ok=true;
        for(int t=0;t<j;++t)if(!(R[t].un&~r.un)&&!(R[t].un&(R[t].p^r.p))){ok=false;break;}
        if(ok)R[j++]=r;
    }
    R.resize(j);
    Dom D{};
    m all=full&~pairB;
    m span[N]{};
    each(i,all)span[i]=bit(i);
    each(i,pairB)span[countr_zero(partner[i])]|=bit(i);
    each(i,all){
        // Through nine outsiders, a family omitting any two
        // forces every role to have a support by 049zf §6.
        D[i]=palette|((opt&bit(i))&&!(n==9&&reqB==2)?NONE:0);
        m A=0;each(j,span[i])A|=adj[j];
        each(j,all){
            m B=0;each(a,span[j])B|=adj[a];
            cmp[i][j]=(A&span[j])?2:(A&B)?1:0;
        }
    }
    nr=0;assert(nf<=10);
    fill_n(touch,N,0);
    for(int i=0;i<nf;++i){
        need[nr]=proj(F[i]);assert(popcount(need[nr])==3);
        each(v,need[nr]){touch[v]|=bit(nr);}
        ++nr;
    }
    for(auto r:R){
        if(has_single_bit(r.un))D[countr_zero(r.un)]&=one(r.left,bool(r.un&r.p));
        if(popcount(r.un)==2&&!replay2(r,D))return;
    }
    if(solve(0,all,D,start))++unresolved;
}
void go(m left){
    if(!left){certify();return;}
    int x=countr_zero((left&~tri)?(left&~tri):left);
    m r=left^bit(x);
    if(tri&bit(x))go(r);
    each(j,eligible[x]&r){
       pairA^=bit(x);pairB^=bit(j);partner[j]=bit(x);
       go(r^bit(j));
       pairA^=bit(x);pairB^=bit(j);
    }
}

int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==2);
    ifstream f(argv[1]);assert(f);
    for(int i=0;i<25;++i)readvec(f,L[i]);
    vector<string> G;
    string s;
    while(cin>>s){
        read(s);if(!deg1)G.push_back(s);
    }
    int number=0;
    while(setup(f)){
        ++number;

        for(auto& d:cache)d.clear();
        int high=min(14-extra,limit-popcount(start));
        for(auto& t:G){
           int k=t[0]-63;
           if(k>high||(k<=8&&reqB==2))continue;
           read(t);
           indep.clear();sets(0,full);go(full);
        }
        if(number<14||number%1000==0)cerr<<"signature "<<number<<" nodes "<<nodes<<" leaves "<<leaves<<" interval "<<interval_count<<endl;
    }
    cout<<"signatures "<<number<<" nodes "<<nodes<<" leaves "<<leaves<<" interval "<<interval_count<<" unresolved "<<unresolved<<endl;
}
