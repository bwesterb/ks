// Exact completion test for the dominated nineteen-ray Conway-Kochen part.
// See 049m. Compile with assertions and signed-overflow checking.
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
constexpr int n=19;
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
vector<Set> F,G;
Set ck;
vector<M> seeds; // all twelve colourings of P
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
I configs[13], nodes[13], walks[5], nfound;
// A row consists of alternatives, each a set of required outside
// positions. Start at a selected vertex, project into successively
// chosen pole planes and stop when a perpendicularity is reached.
struct Paths{
    const Set& K;
    M active;
    int space;
    Set selected;
    vector<R> root;
    R positions[8],history[5];
    Options rows;
    int m;
    Paths(const Graph& graph, const Set& known, M chosen, int budget)
      :K(known),active(POLES&~chosen),space(budget) {
        set<int> pool;
        if(d==1){each(i,chosen&POLES)pool.insert(i);}
        each(i,chosen&~POLES)pool.insert(graph.v[i]);
        // Add potential forced singletons using two unselected vertices.
        // Two old vertices can only force a rational outsider.
        each(i,graph.full&~chosen){
            R x=rays[graph.v[i]];
            each(a,graph.adj[i]&active){
                if(i<n&&(a>=i||d!=1))continue;
                int v=index_of(cross(p[a],x));
                if(v>=n&&!binary_search(K.begin(),K.end(),v))pool.insert(v);
            }
        }
        m=pool.size();
        for(int i:pool){
            selected.push_back(i);root.push_back(rays[i]);
            assert(d==1||!rays[i].b.zero());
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
        if(j>=4||2*j+2+extra(start)>space)return;
        each(a,active){
            if(perp(v,p[a]))continue;
            R x=cross(p[a],v);
            if(x.zero())continue;
            R y=cross(p[a],x);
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
int budget,bound;

struct Test {
    Set K;
    Graph graph;
    int k,cap;
    vector<vector<Options>> rows;
    M done=0;
    Test(Set k0,int hard=12):K(move(k0)),graph(K),k(K.size()),cap(min(hard,budget)),rows(q){}
    // For this seed every extension must be killed. An empty set
    // of rows means the seed has no extension already. A single
    // empty row means the seed cannot be killed on this branch.
    bool prepare(int s){
        if(done&bit(s))return rows[s].empty()||!rows[s][0].empty();
        done|=bit(s);
        auto callback=[&](M chosen){
            rows[s].push_back(Paths(graph,K,chosen,cap-k).options());
            return rows[s].back().empty();
        };
        graph.extend(seeds[s],callback);
        sort(rows[s].begin(),rows[s].end(),[](auto& a,auto& b){return a.size()<b.size();});
        return rows[s].empty()||!rows[s][0].empty();
    }
    void check(const Set& x){
        Set all=join(K,x);
        Graph H(all);
        M dead=0;
        auto found=[](M){return true;};
        for(int i=0;i<q;++i)if(!H.extend(seeds[i],found))dead|=bit(i);
        if(int(all.size())*2+3*(q-popcount(dead))>bound){
            cerr<<"invalid hit "<<d<<" "<<all.size()<<" "<<dead<<"\n";
            assert(false);
        }
        ++nfound;
        if(d==1&&all==ck){assert(dead==FULL);return;}
        cout<<"other "<<d<<" "<<dead<<" "<<all.size();
        for(int a:all){
            auto u=rays[a];
            cout<<" (";
            for(auto z:u.a.x)cout<<z<<",";
            for(auto z:u.b.x)cout<<z<<",";
            cout<<")";
        }
        cout<<endl;
        assert(false);
    }
    // A seed may be left alive for cost three, in addition to
    // cost two for each distinct ray outside P. Otherwise hit all
    // its rows by taking unions of the projection certificates.
    void branch(const Set& x,int s,int row,int lost){
        ++nodes[k];
        int rem=min(cap,(bound-3*lost)/2)-k;
        if(3*lost>bound||(int)x.size()>rem)return;
        if(s==q){check(x);return;}
        bool kill=prepare(s);
        if(row==0&&!rows[s].empty())branch(x,s+1,0,lost+1);
        if(!kill)return;
        auto& tt=rows[s];
        while(row<(int)tt.size()){
            const auto& opts=tt[row];
            bool hit=false;
            for(const auto& w:opts){
                if(w.size()>x.size())break;
                if(incl(w,x)){hit=true;break;}
            }
            if(hit){++row;continue;}
            for(const auto& w:opts){
                if((int)w.size()>rem)break;
                auto u=join(x,w);
                if(int(u.size())<=rem)branch(u,s,row+1,lost);
            }
            return;
        }
        branch(x,s+1,0,lost);
    }
    void run(){
        if(k>cap)return;
        ++configs[k];
        branch({},0,0,0);
    }
};
// Fill K with all outside frames and a maximal family of disjoint
// double pairs outside those frames. Extra branches only weaken tests.
void disjoint_groups(const Set& K,int j){
    if(!K.empty())Test(K).run();
    if(int(K.size())+3>budget)return;
    for(int t=j;t<(int)G.size();++t){
        auto x=join(K,G[t]);
        if(x.size()==K.size()+3)disjoint_groups(x,t+1);
    }
}
void frames(const Set& K,int j){
    disjoint_groups(K,0);
    if((int)K.size()>=budget)return;
    for(int t=j;t<(int)F.size();++t){
        auto x=join(K,F[t]);
        if(x.size()!=K.size()&&int(x.size())<=budget)frames(x,t+1);
    }
}
void initial(){
    Graph gr({});
    // No distribution on six poles selects precisely one per seed.
    M rare=POLES;
    for(int i=0;i<n;++i){
        int count=0;
        for(auto s:seeds)count+=bool(s&bit(i));
        assert(count>=2);
        if(count>2)rare^=bit(i);
    }
    bool ok=false;
    for(auto s:seeds)if(!(s&rare))ok=true;
    assert(ok);
    // With at most nine outsiders all remaining pairs fit directly.
    // For ten or more, force one initial certificate and restart.
    Test({},9).run();
    set<Set> options;
    for(auto s:seeds){
        for(auto& row:Paths(gr,{},s,12).options())options.insert(row);
    }
    cerr<<"initial "<<options.size()<<endl;
    for(auto& w:options){
        assert(w.size()>=3);
        Test(w).run();
    }
}
void report(){
    cerr<<"d "<<d<<" found "<<nfound<<" labels "<<rays.size()<<"\n";
    for(int k=0;k<=12;++k)if(configs[k])cerr<<k<<" "<<configs[k]<<" "<<nodes[k]<<"\n";
    cerr<<"walks";
    for(auto x:walks)cerr<<" "<<x;
    cerr<<endl;
}
void read_data(int a,int b){
    rays.clear();id.clear();F.clear();G.clear();ck.clear();seeds.clear();
    for(int i=0;i<n;++i){
        p[i].read();
        int t=index_of({p[i],{}});
        assert(t==i);
    }
    for(int j=0;j<a+b;++j){
        Set T;
        for(int i=0;i<3;++i){
            R x;x.a.read();x.b.read();
            assert(x.b.zero()==(d==1));
            int t=index_of(x);
            assert(t>=n&&normals(x));
            T.push_back(t);
        }
        sort(T.begin(),T.end());
        (j<a?F:G).push_back(T);
    }
    for(int i=0;i<12;++i){
        V x;x.read();
        if(d==1)ck.push_back(index_of({x,{}}));
    }
    sort(ck.begin(),ck.end());
    Graph core({});
    auto add=[](M s){seeds.push_back(s);return false;};
    core.colour(POLES,0,add);
    sort(seeds.begin(),seeds.end(),[](M a,M b){return make_pair(-popcount(a),a)<make_pair(-popcount(b),b);});
    assert(seeds.size()==12);
    nfound=0;
    for(I& x:configs)x=0;
    for(I& x:nodes)x=0;
    for(I& x:walks)x=0;
}
int main(){
    int a,b;
    while(cin>>d>>a>>b){
        read_data(a,b);
        budget=12;
        bound=d==1?24:35;
        if(d==1)initial();
        frames({},0);
        report();
        assert(nfound==(d==1?8:0));
        assert(cin);
    }
    assert(d==65);
}
