// One-basis extension checker of 049zg. See that note for input streams.
#include <algorithm>
#include <fstream>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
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
 n=s[0]-63;assert(n>0&&n<=12);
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
// The pairA end represents a matched role.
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

// One copy of the 24 old choices per additional slot of the basis.
using bits=__uint128_t;
struct Hash72{
  size_t operator()(bits n)const{return uint64_t(n)^(uint64_t(n>>64)*0xa0761d6478bd642fULL);}
};
constexpr m Q24=bit(24)-1,NONE=bit(28);
int extra,limit;
bool silent,known;
m active_bits,POLES;
bits occ[29],choices;
m valid[29][3],start,stabilizer,banned;

struct Pole{int x,y,z,c;};
Pole L[29];
m cmp[N][N];
struct Open{m un;bits left;m p;};
using Dom=array<m,N>;
vector<Open> lists[N+1];
int state[N];
long long nodes,leaves,unresolved;
m need[10];int nr;
m fans[6][4096][2];
void init(){
  for(int i=0;i<25;++i){
      unsigned x;
      cin>>L[i].x>>L[i].y>>L[i].z>>L[i].c>>x;
      occ[i]=bits(x)|(bits(x)<<24)|(bits(x)<<48);
  }
  assert(cin);
}
struct Star{m support[3];m s,ban;int pole;};
void shape(Star S){
  stabilizer=S.s;
  start=(S.support[0]|S.support[1]|S.support[2])&(bit(25)-bit(13));
  banned=S.ban;choices=0;
  for(int i=0;i<extra;++i){
     occ[25+i]=bits(Q24)<<(24*i);
     choices|=occ[25+i];
     if(extra==2)occ[25+i]&=~occ[S.pole];
  }
  for(int i=0;i<=28;++i){
     fill_n(valid[i],3,0);
     for(int j=0;j<=28;++j){
       auto[a,b,c,t]=L[i];auto[x,y,z,u]=L[j];
       valid[i][0]|=bit(j);
       if(i==j&&i!=28)continue;
       valid[i][1]|=bit(j);
       bool nz=true;
       if(i!=28&&j!=28){
          if(i<25&&j<25)nz=a*x+b*y+c*z;
          else if(i>=25&&j>=25)nz=false;
          else nz=!(S.support[max(i,j)-25]&bit(min(i,j)));
       }
       if(nz)valid[i][2]|=bit(j);
       else if(!((bit(i)|bit(j))&banned))choices&=~(occ[i]&occ[j]);
     }
  }
  assert(choices);
  // These two facts give the cheap row tests in certify().
  each(i,POLES&~banned){
    assert(choices&occ[i]);
    each(j,POLES&~banned)assert(choices&~(occ[i]|occ[j]));
  }
  for(int half=0;half<6;++half){
    for(int A=0;A<4096;++A){
       bits x=bits(A)<<(12*half);
       fans[half][A][0]=fans[half][A][1]=0;
       for(int a=0;a<29;++a){
          if(!(occ[a]&x))fans[half][A][1]|=bit(a);
          if(!(~occ[a]&x))fans[half][A][0]|=bit(a);
       }
    }
  }
}
m canF[28][28],touch[N];

using Triple=array<int,3>;
struct Link{int type;Triple A,B;};
struct Target{m a,b,c;};
vector<Target> across[3][27][27][27];
vector<Link> rel[10];
int orig[10];
// Apply the two-triangle table when its first triangle is assigned.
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

void prepare(istream& cin){
 for(auto& t:across)for(auto& u:t)for(auto& v:u)for(auto& w:v)w.clear();
 for(auto& k:canF)for(auto& t:k)t=0;
 int r;cin>>r;assert(r>0);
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

}

// Which labels eliminate every remaining choice in a signed row?
m one(bits left,int positive){
    m r=~m(0);
    for(int i=0;i<6;++i)r&=fans[i][(left>>(12*i))&4095][positive];
    return r;
}

#include "squared_intervals.hpp"
cosine::Test test_geometric;
long long interval_count;
#include <unordered_map>
unordered_map<bits,array<m,29>,Hash72> cache;
const array<m,29>& restrict2(bits left,bool x,bool y){
   auto [it,inserted]=cache.try_emplace(left|(bits(x)<<72)|(bits(y)<<73));
   if(inserted){
       auto& r=it->second;
       for(int a=0;a<29;++a)r[a]=one(left&(x?occ[a]:~occ[a]),y);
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

m fixers[29];
int orbit[24][29];
unordered_map<m,m> orbit_cache;
void symmetries(){
 for(int i=0;i<24;i++)for(int x=0;x<29;x++){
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
    for(int x=0;x<29;++x){
       bool ok=true;
       each(i,group)if(orbit[i][x]<x){ok=false;break;}
       if(ok)r|=bit(x);
    }
    it->second=r;
 }
 return it->second;
}

// Tests for the remaining old rays, initially set to zero.
vector<m> forbidden;
m pConflict[N],option[N],classV[N];
void oldblock(){
    forbidden.clear();
    int r=known?27:25;
    m allowed=(bit(r)-1)&~banned;
    each(i,allowed){
       auto [a,b,c,u]=L[i];
       each(j,allowed&(bit(i)-1)){
          if(!(valid[i][2]&bit(j)))continue;
          auto [x,y,z,v]=L[j];
          int A=b*z-c*y,B=c*x-a*z,C=a*y-b*x;
          m t=0;bool old=false;
          for(int h=0;h<r;++h){
             auto [d,e,f,w]=L[h];
             if(A*d+B*e+C*f==0)t|=bit(h);
             if(A*e==d*B&&A*f==d*C&&B*f==e*C)old=true;
          }
          t&=allowed;
          if(!old)for(m s=t;s;s=(s-1)&t)if(popcount(s)>=2)forbidden.push_back(s);
       }
       forbidden.push_back(bit(i));
    }
    if(!known){
       auto p=forbidden;
       p.push_back(0);
       for(m v:p)for(int i=25;i<25+extra;++i)if(!(v&~valid[i][2]))forbidden.push_back(v|bit(i));
    }
    sort(forbidden.begin(),forbidden.end());forbidden.erase(unique(forbidden.begin(),forbidden.end()),forbidden.end());
}
unordered_map<bits,vector<m>,Hash72> support_cache;
// Minimal support sets blocking all old choices activated by one class.
const vector<m>& covers(bits live){
    auto [it,added]=support_cache.try_emplace(live);
    auto& ans=it->second;
    if(added){
       if(!live)ans.push_back(0);
       else for(m u:forbidden){
          bits hit=0;each(i,u)hit|=occ[i];
          if(live&~hit)continue;
          bool ok=true;
          each(i,u){
             bits a=0;
             each(j,u^bit(i))a|=occ[j];
             if(!(live&~a)){ok=false;break;}
          }
          if(ok)ans.push_back(u);
       }
    }
    return ans;
}
bits active(m V){
    bits live=0;
    for(auto r:lists[0]){
       bits ok=choices;
       each(i,r.un){
          bits hit=V&bit(i)?choices:occ[state[i]];
          ok&=r.p&bit(i)?hit:~hit;
       }
       live|=ok;
    }
    return live;
}
bool old_geometric(int slots,m used){

    for(int i=0;i<n;++i)if(pairB&bit(i))state[i]=state[countr_zero(partner[i])];
    for(int i=0;i<n;++i)if(state[i]>=13&&state[i]!=28)used|=bit(state[i]);
    used|=active_bits;
    if(popcount(used)+n+slots>18)return false;
    m g[31]{};
    int u[28],h=13;
    for(int i=0;i<13;++i)u[i]=i;
    each(v,used)u[v]=h++;
    m old=(bit(13)-1)|used;
    each(i,old)each(j,old)if(!(valid[i][2]&bit(j))&&i!=j)g[u[i]]|=bit(u[j]);
    for(int i=0;i<n;++i){
        g[h+i]=adj[i]<<h;
        if(state[i]!=28){
           int t=u[state[i]];
           g[h+i]|=bit(t);g[t]|=bit(h+i);
        }
    }

    for(int q=0;q<slots;++q){
       int b=h+n+q;
       each(v,option[q]){g[b]|=bit(u[v]);g[u[v]]|=bit(b);}
       m A=classV[q];
       each(i,pairB)if(A&partner[i])A|=bit(i);
       each(j,A){g[b]|=bit(h+j);g[h+j]|=bit(b);}
    }
    for(int i=0;i<h+n+slots;++i)for(int j=0;j<i;++j){
       m a=g[i]&g[j];
       if(a&(a-1))return false;
    }
    ++interval_count;
    if(test_geometric.refuted(h+n+slots,g,1))return false;
    cout<<"HIT "<<n<<" "<<h<<" "<<pairA<<" "<<pairB;
    for(int i=0;i<n;++i)cout<<" "<<adj[i]<<","<<state[i];
    for(int q=0;q<slots;++q)cout<<" u"<<option[q]<<","<<classV[q];cout<<endl;
    return true;
}

// One class consists of roles using the same initially unselected ray.
bool partition(m Z,m req,int k,m cs,int q){
    if(!req)return old_geometric(q,cs);
    if(k<=0)return false;
    int i=countr_zero(req);
    Z^=bit(i);
    m left=Z;
    each(j,Z)if(cmp[i][j])left^=bit(j);
    for(m a=left;;a=(a-1)&left){
       bool ok=true;
       each(j,a)each(h,a)if(cmp[j][h]&&j<h){ok=false;break;}
       m V=a|bit(i);
       if(ok){
          m clash=0;each(z,V)clash|=pConflict[z];
          for(m u:covers(active(V))){
             if(clash&u)continue;
             m used=cs|(u&(bit(25)-bit(13)));
             int p=q+1;
             if(popcount(used)+n+p>18-extra)continue;
             option[q]=u;classV[q]=V;
             if(partition(Z^a,req&~V,min(14-extra-n-p,18-extra-n-p-popcount(used)),used,p))return true;
          }
       }
       if(!a)break;
    }
    return false;
}
bool single_possible(m cs){
   m Z=0;
   each(i,full&~pairB)if(state[i]==28){
      Z|=bit(i);
      m clash=0;
      each(j,full&~pairB)if(state[j]!=28&&cmp[i][j]==2)clash|=bit(state[j]);
      pConflict[i]=clash;
   }
   return partition(Z,Z&(pairA|deg2),min(14-extra-n,18-extra-n-popcount(cs)),cs,0);
}
bool enough(m D,int k){
   if(!D)return true;
   if(k<=0)return false;
   int i=countr_zero(D);
   m L=D^bit(i),others=L;
   each(a,L)if(cmp[i][a])others^=bit(a);
   for(m J=others;;J=(J-1)&others){
      bool ok=true;
      each(a,J)each(b,J)if(cmp[a][b]&&a<b){ok=false;break;}
      if(ok&&enough(L^J,k-1))return true;
      if(!J)break;
   }
   return false;
}
bool solve(int h,m todo,Dom D,m group,m cs=0){
 ++nodes;

 if(!silent&&!todo){++leaves;return old_geometric(0,cs);}
 m fixed=0;
 if(silent)for(int i=0;i<n;++i)if(((pairA|deg2)&~pairB&bit(i))&&D[i]==NONE)fixed|=bit(i);
 if(!enough(fixed,min(14-extra-n,18-extra-n-popcount(cs))))return false;
 if(!todo){++leaves;return single_possible(cs);}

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
          if(a!=28&&state[i]!=28&&!(E[j]&=(canF[a][state[i]]|NONE))){ok=false;break;}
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
// Build and minimize the signed rows for this matching.
void certify(m U){

    m opt=tri&~(deg2|pairA|pairB);
    ++serial;
    auto& R=lists[0];R.clear();
    for(m s:indep){
       m A=pairA&~proj(s),B=proj(s&tri)&~U;
       if(!A&&popcount(B)<=2)return;
       if(!silent&&!B&&popcount(A)<=1)return;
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
    m all=full&~(pairB|U);
    m span[N]{};
    each(i,all)span[i]=bit(i);
    each(i,pairB)span[countr_zero(partner[i])]|=bit(i);
    each(i,all){
        D[i]=(POLES&~banned)|((silent||(opt&bit(i)))?NONE:0);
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
        each(v,need[nr]){
            if(!silent&&known)D[v]&=POLES;
            touch[v]|=bit(nr);
        }
        ++nr;
    }
    if(!silent&&known)links();
    else for(int t=0;t<nr;++t)rel[t].clear();
    each(i,U)state[i]=28;
    if(silent)for(auto r:R)if(has_single_bit(r.un))D[countr_zero(r.un)]=NONE;
    if(solve(0,all,D,stabilizer,start))++unresolved;
}
void test(){
    // In the mixed case with exact positions and no remaining old
    // rays, use the additional unsupported-set enumeration of 049zd.
    if(!known||silent||!nf){certify(0);return;}
    m opt=tri&~(deg2|pairA|pairB);
    for(m U=opt;;U=(U-1)&opt){
       m essential=0;
       for(int i=0;i<nf;++i){
          m A=F[i]&U;
          if(has_single_bit(A))essential|=A;
       }
       if(essential==U)certify(U);
       if(!U)break;
    }
}
void go(m left){
    if(!left){test();return;}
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
    assert(argc==4);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    prepare(cin);
    symmetries();
    m base[25][25];
    for(int i=0;i<25;++i)for(int j=0;j<25;++j)base[i][j]=canF[i][j];
    string type=argv[1],mode=argv[2];
    assert(type=="mixed"||type=="triangle");
    assert(mode=="exact"||mode=="more");
    extra=type=="mixed"?2:3;
    silent=mode=="more";
    limit=18-extra-int(silent);
    POLES=bit(25+extra)-1;
    active_bits=POLES&~(bit(25)-1);
    vector<string> G;
    string s;
    while(cin>>s){
        read(s);
        if(!deg1&&n<=limit-4)G.push_back(s);
    }
    ifstream f(argv[3]);
    assert(f);
    int size=14;
    if(extra==3){
        int r;
        f>>r>>size;
        assert(size==126&&r==67);
    }else if(silent)size+=4;
    for(int idx=0;idx<size;++idx){
        Star S{};
        known=extra==2&&idx<14;
        if(known){
            m inc;
            f>>S.pole>>L[25].x>>L[25].y>>L[25].z
             >>L[26].x>>L[26].y>>L[26].z>>S.s>>inc>>S.ban;
            assert(f);
            prepare(f);
            for(int i=0;i<2;++i){
                auto [a,b,c,t]=L[25+i];
                for(int j=0;j<25;++j)if(!(S.ban&bit(j))){
                    auto [x,y,z,u]=L[j];
                    if(a*x+b*y+c*z==0)S.support[i]|=bit(j);
                }
            }
            assert((S.support[0]&S.support[1])==bit(S.pole));
            assert(((S.support[0]|S.support[1])&(bit(25)-bit(13)))==inc);
        }else{
            // The common 506-row table is only applied to triples
            // of roles labelled by members of Z.
            for(int a=0;a<25+extra;++a)for(int b=0;b<25+extra;++b)
                canF[a][b]=a<25&&b<25?(base[a][b]|active_bits):POLES;
            if(extra==2){
                int P[]={0,1,4,13};
                S.pole=P[idx-14];
                S.s=fixers[S.pole];
                S.support[0]=S.support[1]=bit(S.pole);
            }else{
                f>>S.support[0]>>S.support[1]>>S.support[2]>>S.s>>S.ban;
                assert(f);
            }
        }
        shape(S);
        cache.clear();
        support_cache.clear();
        if(silent)oldblock();
        for(const auto& graph:G){
            read(graph);
            indep.clear();
            sets(0,full);
            go(full);
        }
        cerr<<"finished "<<idx+1<<" nodes "<<nodes<<" leaves "<<leaves
            <<" interval "<<interval_count<<endl;
    }
    cout<<"graphs "<<G.size()<<" signatures "<<size
        <<" nodes "<<nodes<<" leaves "<<leaves
        <<" interval "<<interval_count<<" unresolved "<<unresolved<<endl;
}
