// Exact completion test for the dominated Yu-Oh thirteen rays.
// See 049s and the propagation argument of 049m. Compile with assertions and signed-overflow checking.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;

// A ray R represents R.a + sqrt(d) R.b. At d = 1 the second term is zero.
using I = long long;
using M = uint32_t;
constexpr M bit(int i) {return M(1)<<i;}
#define each(i,S) for (M _##i=(S); _##i; _##i&=_##i-1) if(int i=countr_zero(_##i); true)
constexpr int n=13;
constexpr int q=12;
constexpr M POLES=(1<<n)-1;
constexpr M FULL=(1<<q)-1;
int d;
struct V {
    I x[3];
    bool operator==(const V&) const=default;
    auto operator<=>(const V&) const=default;
    I operator[](int i)const{return x[i];}
    I& operator[](int i){return x[i];}
    bool zero()const{return x[0]==0&&x[1]==0&&x[2]==0;}
    void read(){for(I& i:x)cin>>i;}
};
V operator*(I k,V v){return V{k*v[0],k*v[1],k*v[2]};}
V operator+(V a,V b){return V{a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
V operator-(V a,V b){return a+(-1)*b;}
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return V{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
struct R {
    V a,b;
    bool operator==(const R&)const=default;
    auto operator<=>(const R&)const=default;
    bool zero()const{return a.zero()&&b.zero();}
};
R cross(V p,R v){return {cross(p,v.a),cross(p,v.b)};}
bool perp(R x,R y) {
    return dot(x.a,y.a)+d*dot(x.b,y.b)==0 &&
           dot(x.a,y.b)+dot(x.b,y.a)==0;
}
bool perp(R x,V p){return !dot(x.a,p)&&!dot(x.b,p);}
R canonical(R x){
    int i=0;
    while(i<3&&!x.a[i]&&!x.b[i])++i;
    assert(i<3);
    if(!x.b.zero()) {
        x={x.a[i]*x.a-d*x.b[i]*x.b, x.a[i]*x.b-x.b[i]*x.a};
        assert(!x.b[i]&&x.a[i]);
    }
    I g=0;
    for(I j:x.a.x)g=gcd(g,j);
    for(I j:x.b.x)g=gcd(g,j);
    assert(g);
    if(x.a[i]<0)g=-g;
    for(I& j:x.a.x)j/=g;
    for(I& j:x.b.x)j/=g;
    return x;
}

using Set = vector<int>;
Set join(const Set& x,const Set& y){
    Set z;
    set_union(x.begin(),x.end(),y.begin(),y.end(),back_inserter(z));
    return z;
}
bool incl(const Set& x,const Set& y){
    return includes(y.begin(),y.end(),x.begin(),x.end());
}
V p[n];
vector<R> rays;
map<R,int> id;
int index_of(R x) {
    x=canonical(x);
    auto[it,fresh]=id.emplace(x,(int)rays.size());
    if(fresh)rays.push_back(x);
    return it->second;
}
vector<Set> F;
vector<M> seeds; // twelve colourings of the poles which select a body diagonal
M normals(R u){
    M a=0;
    for(int i=0;i<n;++i)if(perp(u,p[i]))a|=bit(i);
    return a;
}
// In Graph masks, bit i stands for the global label v[i].
struct Graph{
    Set v;
    M adj[31]{};
    M full;
    vector<M> triples;
    Graph(Set known){
        for(int i=0;i<n;++i)v.push_back(i);
        v.insert(v.end(),known.begin(),known.end());
        int m=v.size();
        assert(m<=31);
        full=bit(m)-1;
        for(int j=0;j<m;++j)for(int i=0;i<j;++i)if(perp(rays[v[i]],rays[v[j]])){
            each(k,adj[i]&adj[j])triples.push_back(bit(i)|bit(j)|bit(k));
            adj[i]|=bit(j);adj[j]|=bit(i);
        }
    }
    template<class Callback>
    bool colour(M available, M chosen,Callback& callback) const{
        M row=~M(0);
        for(M t:triples)if(!(t&chosen)){
            M u=t&available;
            if(!u)return false;
            if(popcount(u)<popcount(row))row=u;
        }
        if(row==~M(0))return callback(chosen);
        each(i,row)if(colour(available&~adj[i],chosen|bit(i),callback))return true;
        return false;
    }
    template<class Callback>
    bool extend(M chosen,Callback& callback) const{
        M mask=full&~POLES;
        each(i,chosen)mask&=~adj[i];
        return colour(mask,chosen,callback);
    }
};
using Options=vector<Set>;
I configs[19], nodes[19], walks[7];
// A row consists of alternatives, each a set of required outside
// positions. Start at a selected vertex, project into successively
// chosen pole planes and stop when a perpendicularity is reached.
struct Paths{
    const Set& K;
    M active;
    int space;
    Set selected;
    vector<R> root;
    R positions[12],history[7];
    Options rows;
    int m;
    Paths(const Graph& graph, const Set& known, M chosen, int budget)
      :K(known),active(POLES&~chosen),space(budget) {
        set<int> pool;
        // A selected pole cannot block an active pair. Each endpoint
        // has exactly one supporting pole, which is unselected.
        each(i,chosen&~POLES)pool.insert(graph.v[i]);
        // Add potential forced singletons using two unselected vertices.
        // Two old vertices can only force a rational outsider.
        each(i,graph.full&~chosen){
            R x=rays[graph.v[i]];
            each(a,graph.adj[i]&active){
                if(i<n&&a>=i)continue;
                int v=index_of(cross(p[a],x));
                if(v>=n&&!binary_search(K.begin(),K.end(),v))pool.insert(v);
            }
        }
        m=pool.size();
        for(int i:pool){
            selected.push_back(i);root.push_back(rays[i]);
        }
    }
    bool extra(int i) const{
        int u=selected[i];
        return u>=n&&!binary_search(K.begin(),K.end(),u);
    }
    int start;
    void put(int end,int len){
        if(2*len+extra(start)+(end<0?0:extra(end))>space)return;
        Set t;
        if(extra(start))t.push_back(selected[start]);
        if(end>=0&&extra(end))t.push_back(selected[end]);
        for(int i=0;i<2*len;++i){
            int a=index_of(positions[i]);
            if(a<n||binary_search(K.begin(),K.end(),a))return;
            t.push_back(a);
        }
        sort(t.begin(),t.end());
        // All pairs of a witness are disjoint, including their
        // disjointness from the extra singleton roots.
        if(adjacent_find(t.begin(),t.end())!=t.end())return;
        rows.push_back(move(t));
    }
    void path(int j){
        ++walks[j];
        R v=history[j];
        if(j){
            bool clash=false;
            for(int i=0;i<j;++i)if(perp(history[i],v)){clash=true;break;}
            if(clash){put(-1,j);return;}
        }
        // A clash with a mandatory source certifies a shorter option.
        // Optional sources must also be considered absent.
        for(int b=0;b<m;++b)if(b!=start&&perp(root[b],v)){
            put(b,j);
            if(!extra(b))return;
        }
        if(j>=6||2*j+2+extra(start)>space)return;
        each(a,active){
            if(perp(v,p[a]))continue;
            R x=cross(p[a],v);
            if(x.zero())continue;
            R y=cross(p[a],x);
            if(normals(x)!=bit(a)||normals(y)!=bit(a))continue;
            positions[2*j]=x;positions[2*j+1]=y;
            history[j+1]=y;
            path(j+1);
        }
    }
    Options options(){
        for(start=0;start<m;++start)if(extra(start)<=space){
            history[0]=root[start];
            path(0);
        }
        sort(rows.begin(),rows.end());
        rows.erase(unique(rows.begin(),rows.end()),rows.end());
        sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.size()<b.size();});
        return move(rows);
    }
};

set<Set> patterns;
void read_data(){
    int a,b;d=5;
    cin>>a>>b;assert(a==4&&b==8);
    for(int i=0;i<n;++i){
        p[i].read();
        int t=index_of({p[i],{}});
        assert(t==i);
    }
    for(int j=0;j<a+b;++j){
        Set T;
        for(int i=0;i<3;++i){
            R x;x.a.read();x.b.read();
            assert(x.b.zero()==(j<a));
            int t=index_of(x);
            assert(t>=n&&has_single_bit(normals(x)));
            T.push_back(t);
        }
        sort(T.begin(),T.end());
        F.push_back(T);
    }
    int z;cin>>z;cerr<<"patterns "<<z<<endl;
    while(z--){
        Set x;
        for(int i=0;i<18;i++){
           V a;a.read();
           x.push_back(index_of({a,{}}));
        }
        sort(x.begin(),x.end());
        patterns.insert(x);
    }
    Graph core({});
    for(M c=0;c<=POLES;c++)if(popcount(c)==4){
       bool ok=true;
       each(i,c)if(core.adj[i]&c)ok=false;
       for(M t:core.triples)if(!(t&c))ok=false;
       if(ok)seeds.push_back(c);
    }
    assert(cin&&seeds.size()==12&&patterns.size()==6);
    for(M c:seeds){
        int bodies=0;
        each(i,c)bodies+=dot(p[i],p[i])==3;
        assert(bodies==1);
    }
    for(int i=0;i<n;++i){
        int hits=0;
        for(M c:seeds)hits+=bool(c&bit(i));
        assert(hits>=3);
    }
    auto found=[](M){return true;};
    for(auto& K:patterns){
        Graph g(K);
        assert(!g.colour(g.full,0,found));
    }
}

long long dead[19],leaves;
set<Set> checked;
I initial[19];
void visit(const Set& K, int nf=0){
  int k=K.size(),rem=18-k;
  ++nodes[k];
  Graph h(K);
  // The actual outside frames were all included at the start.
  int t=0;
  for(M a:h.triples)if(!(a&POLES))++t;
  if(t>nf)return;
  assert(t==nf);
  ++configs[k];
  // For 7 pairs require one selected pole, so cover all poles by a family of seeds.
  M uncovered=POLES;
  bool some=false;
  Options opts;
  for(M s:seeds){
     if(some&&!(s&uncovered))continue;
     // One extending colouring is enough for the current seed.
     auto early=[&](M c){
        some=true;
        uncovered&=~s;
        auto w=Paths(h,K,c,rem).options();
        opts.insert(opts.end(),w.begin(),w.end());
        return true;
     };
     h.extend(s,early);
     if(!uncovered||((k==0||rem<=13)&&some))break;
  }
  if(!some){
     // This whole union has no colouring which selects a body.
     // Directly verify that the union is one of the known sets.
     if(!patterns.count(K)){
       cerr<<"OTHER "<<k;
       for(int a:K){
         cerr<<"  ";for(I x:rays[a].a.x)cerr<<x<<",";
         for(I x:rays[a].b.x)cerr<<x<<",";
       }cerr<<endl;assert(false);
     }
     ++leaves;return;
  }
  // When K is empty the first seed suffices by symmetry.
  if(k&&rem>=14)assert(!uncovered);
  if(!k||rem>=14){
    sort(opts.begin(),opts.end());opts.erase(unique(opts.begin(),opts.end()),opts.end());
    cerr<<"pivot "<<k<<" opts "<<opts.size()<<" labels "<<rays.size()<<endl;
  }
  for(const auto& w:opts){
    assert(!w.empty());
    auto u=join(K,w);
    if(u.size()<=9&&!checked.insert(u).second)continue;
    visit(u,nf);
  }
}
void frames(const Set& K,int i=0){
    ++initial[K.size()];
    checked.clear();
    visit(K,K.size()/3);
    if(K.size()==18)return;
    for(int t=i;t<12;++t){
       auto u=join(K,F[t]);
       assert(u.size()==K.size()+3);
       frames(u,t+1);
    }
}
void report(){
  cerr<<"leaves "<<leaves<<" labels "<<rays.size()<<endl;
  for(int i=0;i<19;++i)if(nodes[i])cerr<<i<<" "<<initial[i]<<" "<<nodes[i]<<" "<<configs[i]<<endl;
  for(I i:walks)cerr<<i<<" ";cerr<<endl;
}
int main(){
 read_data();
 frames({});
 report();
 assert(leaves>0);
}
