// Check one unsupported outsider on at least two bases, as in 049za.
// The input tensor comes from yu_double.py. Matrix R acts on the
// unsupported ray x, with columns a,b,c. All dot and cross product
// identities among such vectors are tested on the tensor rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

using I=long long;
constexpr int bit(int i){return 1<<i;}
constexpr int n=13,q=12;
constexpr int POLES=(1<<n)-1,FULL=(1<<q)-1;
#define each(i,S) for(int _##i=(S); _##i; _##i&=_##i-1) if(int i=countr_zero(unsigned(_##i)); true)

struct V {
    I x[3];
    I operator[](int i)const{return x[i];}
    I& operator[](int i){return x[i];}
    void read(){for(I& i:x)cin>>i;}
};
struct R {
    V a,b,c;
    void read(){a.read();b.read();c.read();}
};
const R start={{1,0,0},{0,1,0},{0,0,1}};
R tensor[4];
int degree,m;
V p[n];
int seats[q],active[n],adj[n],frame[3];

I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return V{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
R cross(int i,R v){return {cross(p[i],v.a),cross(p[i],v.b),cross(p[i],v.c)};}
V mul(R v,V x){
   V t;
   for(int i=0;i<3;i++)t[i]=x[0]*v.a[i]+x[1]*v.b[i]+x[2]*v.c[i];
   return t;
}
R omega(R a,R b){
   return {mul(a,b.a),mul(a,b.b),mul(a,b.c)};
}
I prod(R a,R b){return dot(a.a,b.a)+dot(a.b,b.b)+dot(a.c,b.c);}
bool perp(R a,R b){
   for(int i=0;i<degree;i++)if(prod(a,omega(b,tensor[i])))return false;
   return true;
}

R v[9],other[8];
int pole[8];

void init(){
  for(V& x:p)x.read();
  for(int& s:seats)cin>>s;
  for(int i=0;i<n;++i){
    for(int s=0;s<q;++s)if(!(seats[s]&bit(i)))active[i]|=bit(s);
    for(int j=0;j<n;++j)if(i!=j&&dot(p[i],p[j]))adj[i]|=bit(j);
  }
  v[0]=start;
}
void read(){
   cin>>degree>>m;
   assert(degree>=3&&degree<=4&&m>=2&&m<=3);
   for(int i=0;i<degree;i++)tensor[i].read();
   for(int j=0;j<m;j++){
       int a,b;cin>>a>>b;frame[j]=bit(a)|bit(b);
       assert(perp(cross(a,start),cross(b,start)));
   }
   assert(cin);
}
using Set=vector<int>;
using Options=vector<Set>;
vector<pair<R,R>> pairs[n];
int index0[n][1024];
int npairs;
Options rows[12];
int position(int t,R x,R y){
    for(int i=0;i<int(pairs[t].size());++i){
        auto &[u,v]=pairs[t][i];
        if(perp(x,u)||perp(x,v))return index0[t][i];
    }
    int i=pairs[t].size();
    assert(i<1024);
    pairs[t].push_back({x,y});
    return index0[t][i]=npairs++;
}

// Two IDs per pair, or one when an endpoint is already on an x basis.
void witness(int j,int choices,int cost,int F){
    Set r;
    for(int i=0;i<j;++i){
        int t=pole[i],a=position(t,other[i],v[i+1]);
        r.push_back(2*a);
        if(!(F&bit(t))||(!perp(other[i],start)&&!perp(v[i+1],start)))r.push_back(2*a+1);
    }
    sort(r.begin(),r.end());
    assert(adjacent_find(r.begin(),r.end())==r.end());
    assert(int(r.size())+1+int(popcount(unsigned(F)))==cost);
    each(s,choices)rows[s].push_back(r);
}

Set join(const Set& x,const Set& y){
    Set z;
    set_union(x.begin(),x.end(),y.begin(),y.end(),back_inserter(z));
    return z;
}
bool incl(const Set& x,const Set& y){
    return includes(y.begin(),y.end(),x.begin(),x.end());
}

int Fnow;
bool same(R a,R b){
   for(int i=0;i<degree;i++){
      R c=omega(a,tensor[i]);
      V u=cross(c.a,b.a),v=cross(c.b,b.b),w=cross(c.c,b.c);
      for(int k=0;k<3;++k)if(u[k]+v[k]+w[k])return false;
   }
   return true;
}
struct Graph {
   vector<R> rays;
   vector<int> sup,adj,rows;
   void append(R x,int support){
       for(auto a:rays)if(same(a,x))return;
       int j=rays.size();assert(j<30);
       rays.push_back(x);sup.push_back(support);adj.push_back(0);
       for(int i=0;i<j;++i)if(perp(x,rays[i])){
           each(k,adj[i]&adj[j])rows.push_back(bit(i)|bit(j)|bit(k));
           adj[i]|=bit(j);adj[j]|=bit(i);
       }
   }
   bool visit(int avail,int chosen,const vector<int>& required)const{
       for(int t:required)if(!(t&chosen)){
          each(j,t&avail)if(visit(avail&~adj[j],chosen|bit(j),required))return true;
          return false;
       }
       return true;
   }
   bool extends(int seed)const{
       int avail=0;
       vector<int> required=rows;
       for(int j=0;j<int(rays.size());++j)if(!(sup[j]&seed)){
           avail|=bit(j);
           if(sup[j])each(k,adj[j]&(bit(j)-1))if(sup[k]==sup[j])required.push_back(bit(k)|bit(j));
       }
       return visit(avail&~1,0,required); // x is the first position and is left unselected.
   }
   int count(int mask)const{
       int L=0;
       each(i,mask)L+=!extends(seats[i]);
       return L;
   }
};
void repair(const Set& K,int size,int dead){
    // At most two further positions could violate the inequality.
    assert(3*int(popcount(unsigned(dead)))<2*(size+3));
    Graph G;
    G.append(start,0);
    each(t,Fnow)G.append(cross(t,start),bit(t));
    for(int t=0;t<n;++t)for(int j=0;j<int(pairs[t].size());++j)
        if(binary_search(K.begin(),K.end(),2*index0[t][j])){
            G.append(pairs[t][j].first,bit(t));
            G.append(pairs[t][j].second,bit(t));
        }
    assert(int(G.rays.size())==size);
    // Include all possible singletons for free.
    each(t,Fnow)G.append(cross(t,cross(t,start)),bit(t));
    cout<<" repair "<<size<<" "<<dead<<" "<<G.count(dead);
    assert(3*G.count(dead)<2*size);
    if(3*int(popcount(unsigned(dead)))>=2*(size+2)){
       // One additional whole pair, if consequential, contacts
       // a selected outsider in a successful extension to G.
       int tcount=0;
       for(int t=0;t<n;++t)for(int j=1;j<int(G.rays.size());++j){
          if(!dot(p[t],p[countr_zero(unsigned(G.sup[j]))])||G.sup[j]==bit(t))continue;
          R a=cross(t,G.rays[j]),b=cross(t,a);
          Graph H=G;
          H.append(a,bit(t));H.append(b,bit(t));
          ++tcount;
          assert(3*H.count(dead)<2*(size+2));
       }
       cout<<" extra "<<tcount;
    }
    cout<<endl;
}

int best[19];
I nodes;

void branch(const Set& K,int k){
   ++nodes;
   int size=K.size()+k;
   int mask=0,L=0;
   for(int i=0;i<12;++i){
       bool hit=false;
       for(const auto& r:rows[i]){
           if(r.size()>K.size())break;
           if(incl(r,K)){hit=true;break;}
       }
       if(hit)mask|=bit(i);
       L+=hit;
   }
   for(int i=size;i<=18;++i)if(best[i]<L){
       best[i]=L;
   }
   static set<Set> checked;
   if(K.empty())checked.clear();
   if(!checked.insert(K).second)return;
   if(3*L>=2*size)repair(K,size,mask);
   for(int i=0;i<12;++i)for(const auto& r:rows[i]){
       auto u=join(K,r);
       if(u.size()==K.size()||int(u.size())+k>18)continue;
       branch(u,k);
   }
}

// Every step uses a new pair at an unselected pole. The next
// endpoint must be perpendicular to the current choice.
void visit(int j,int choices,int cost,int F){
    for(int i=0;i<j;++i)if(perp(v[j],v[i])){
         witness(j,choices,cost,F);
         return;
    }
    if(j==8||cost==18)return;
    each(t,j?adj[pole[j-1]]:POLES){
       int c=choices&active[t];
       if(!c)continue;
       R x=cross(t,v[j]),y=cross(t,x);
       bool ok=true;
       for(int i=0;i<j;++i)if(pole[i]==t&&(perp(x,other[i])||perp(x,v[i+1]))){ok=false;break;}
       if(!ok)continue;
       int add=2;
       if((F&bit(t))&&(perp(x,start)||perp(y,start)))add=1;
       if(cost+add>18)continue;
       pole[j]=t;other[j]=x;v[j+1]=y;
       visit(j+1,c,cost+add,F);
    }
}

int main(){
 init();
 for(int i=0;i<10;++i){
     read();
     for(int b=1;b<bit(m);++b)if(popcount(unsigned(b))>=2){
        int F=0;each(a,b)F|=frame[a];
        for(auto& u:pairs)u.clear();
        for(auto& u:rows)u.clear();
        npairs=0;
        visit(0,FULL,1+popcount(unsigned(F)),F);
        for(auto& row:rows){
            sort(row.begin(),row.end());
            row.erase(unique(row.begin(),row.end()),row.end());
            sort(row.begin(),row.end(),[](auto& a,auto& b){return a.size()<b.size();});
        }
        Fnow=F;nodes=0;
        fill_n(best,19,0);
        branch({},1+popcount(unsigned(F)));
        cout<<i<<" "<<F;
        for(int x:best)cout<<" "<<x;
        cout<<" pairs "<<npairs<<" nodes "<<nodes<<endl;
     }
 }
}
