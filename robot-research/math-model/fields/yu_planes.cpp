// Missing poles in the thirteen Yu-Oh planes, see 049v.
// Adapted from yu_completion.cpp (049s). Compile with assertions and signed-overflow checking.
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
using M = uint64_t;
constexpr M bit(int i) {return M(1)<<i;}
#define each(i,S) for (M _##i=(S); _##i; _##i&=_##i-1) if(int i=countr_zero(_##i); true)
constexpr int n=13;
constexpr int q=12;
constexpr M POLES=(1<<n)-1;
constexpr M FULL=(1<<q)-1;
M old;int budget,depth;
vector<M> bad;
map<M,vector<M>> masks;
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
vector<M> seeds; // admissible colourings of the poles present
M normals(R u){
    M a=0;
    for(int i=0;i<n;++i)if(perp(u,p[i]))a|=bit(i);
    return a;
}
// In Graph masks, bit i stands for the global label v[i].
struct Graph{
    Set v;
    M adj[48]{};
    M full;
    vector<M> triples;
    Graph(Set known){
        for(int i=0;i<n;++i)v.push_back(i);
        v.insert(v.end(),known.begin(),known.end());
        int m=v.size();
        assert(m<=48);
        full=(bit(m)-1)&~(POLES^old);
        for(int j=0;j<m;++j)for(int i=0;i<j;++i)if((full&bit(i))&&(full&bit(j))&&perp(rays[v[i]],rays[v[j]])){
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
I configs[32], nodes[32], walks[8];
// A row consists of alternatives, each a set of required outside
// positions. Start at a selected vertex, project into successively
// chosen pole planes and stop when a perpendicularity is reached.
struct Paths{
    const Set& K;
    M active;
    int space;
    Set selected;
    vector<R> root;
    R positions[14],history[8];
    Options rows;
    int m;
    Paths(const Graph& graph, const Set& known, M chosen, int budget)
      :K(known),active(old&~chosen),space(budget) {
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
        if(j>=depth||2*j+2+extra(start)>space)return;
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


void read_data(){
    int a,b;d=5;old=POLES;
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
    // Skip the six full-pole witnesses carried by the common stream.
    int z;cin>>z;assert(z==6);
    for(int i=0;i<18*z;++i){
        V x;x.read();
    }
    assert(cin);
}

set<Set> checked;
I initial[32], cases[12];
int cover_size[12];
// Seek at most h extending choices which cover all poles in need.
bool cover(const vector<M>& live, vector<int>& which,M need,int h){
   if(!need)return true;
   if(!h)return false;
   int a=countr_zero(need);
   for(int i=0;i<int(live.size());++i)if(live[i]&bit(a)){
      which.push_back(i);
      if(cover(live,which,need&~live[i],h-1))return true;
      which.pop_back();
   }
   return false;
}
void visit(const Set& K, int nf=0){
  int k=K.size(),rem=budget-k;
  ++nodes[k];
  Graph h(K);
  // A branch guessing too few outside frames can be discarded.
  int t=0;
  for(M a:h.triples)if(!(a&POLES))++t;
  if(t>nf)return;
  assert(t==nf);
  ++configs[k];
  int unknown=rem/2;
  assert(unknown<=11);
  ++cases[unknown];
  int steps=unknown==11?7:6;
  int wanted=unknown-steps;
  vector<M> live;
  for(M s:seeds){
     // A subset adds nothing to the coverage and leaves more poles active.
     bool sub=false;
     for(M x:live)if(!(s&~x)){sub=true;break;}
     if(sub)continue;
     auto early=[&](M c){live.push_back(c);return true;};
     if(h.extend(s,early)&&wanted<=0)break;
  }
  assert(!live.empty());
  // If eleven pairs are possible, use only colourings for which
  // no active-pole set from 049u is contained in the remaining poles.
  if(steps==7){
     erase_if(live,[](M c){
        for(M g:bad)if(!(g&~(old&~c)))return true;
        return false;
     });
  }
  vector<int> which;
  if(wanted>0){
    int bound=wanted==1?13:(unknown-1)/(wanted-1);
    bool ok=false;
    for(int h=1;h<=bound;++h)if(cover(live,which,old,h)){ok=true;break;}
    assert(ok);
    assert(!which.empty());
    assert(unknown-(unknown+int(which.size())-1)/int(which.size())<=steps);
    cover_size[unknown]=max(cover_size[unknown],int(which.size()));
  }else which.push_back(0);
  depth=steps;
  Options opts;
  for(int i:which){
      auto w=Paths(h,K,live[i],rem).options();
      opts.insert(opts.end(),w.begin(),w.end());
  }
  if(which.size()>1){
    sort(opts.begin(),opts.end());opts.erase(unique(opts.begin(),opts.end()),opts.end());
  }
  for(const auto& w:opts){
    assert(!w.empty());
    auto u=join(K,w);
    if(u.size()<=9&&!checked.insert(u).second)continue;
    visit(u,nf);
  }
}
void frames(const Set& K,int i=0,M fs=0){
    // A quadrant certificate works on every subset of its outside frames.
    bool safe=false;
    for(M a:masks[old])if(!(fs&~a)){safe=true;break;}
    if(!safe){
      ++initial[K.size()];
      checked.clear();
      assert((budget-int(K.size()))/2<=11);
      visit(K,K.size()/3);
    }
    if(int(K.size())+3>budget)return;
    for(int t=i;t<12;++t){
       auto u=join(K,F[t]);
       assert(u.size()==K.size()+3);
       frames(u,t+1,fs|bit(t));
    }
}
void start(M y){
  old=y;budget=31-popcount(old);
  seeds.clear();
  Graph H({});
  M body=bit(4)|bit(6)|bit(10)|bit(12);
  for(M s=old;;s=(s-1)&old){
     bool ok=true;
     if((body&old)==body&&!(s&body))ok=false;
     for(M t:H.triples)if(!(s&t))ok=false;
     each(i,s)if(H.adj[i]&s)ok=false;
     if(ok)seeds.push_back(s);
     if(!s)break;
  }
  sort(seeds.begin(),seeds.end(),[](M a,M b){return make_pair(-popcount(a),a)<make_pair(-popcount(b),b);});

}
int main(){
    read_data();
    M z,w;
    for(int j=0;j<103;++j){cin>>z;bad.push_back(z);}
    while(cin>>z>>w){
        assert(z<=POLES&&!masks.contains(z));
        masks[z].resize(w);
        for(M& q:masks[z]){
            cin>>q;
            assert(cin&&q<bit(12));
        }
    }
    assert(masks.size()==552);
    for(int r=0;r<13;++r){
        I shapes=0;
        fill(initial,initial+32,0);
        fill(nodes,nodes+32,0);
        fill(configs,configs+32,0);
        for(auto& [u,row]:masks)if(popcount(u)==r){
            ++shapes;
            start(u);
            frames({});
        }
        cout<<r<<" "<<shapes<<" "<<accumulate(initial,initial+32,0LL)<<" "
            <<accumulate(nodes,nodes+32,0LL)<<" "<<accumulate(configs,configs+32,0LL)<<endl;
    }
    cerr<<"upper limits"<<endl;
    for(int j=0;j<12;++j)cerr<<j<<" "<<cases[j]<<" "<<cover_size[j]<<endl;
    cerr<<"walks";
    for(I i:walks)cerr<<" "<<i;
    cerr<<endl;
}
