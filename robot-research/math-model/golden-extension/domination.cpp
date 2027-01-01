// Exact completion test for the golden thirteen. See 106b.
// Adapted from ../fields/ck_projection.cpp, here the ground field is
// Q(phi), the metric is diagonal, and several fields coexist in a state.
// Use C++20 with assertions and signed-overflow checking.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

using I=__int128_t;
using M=uint32_t;
using Set=vector<int>;
using Options=vector<Set>;
constexpr M bit(int i){return M(1)<<i;}
constexpr M poles=bit(13)-1;
constexpr int cap=18;
#define each(i,S) for (M _##i=(S); _##i; _##i&=_##i-1) if(int i=countr_zero(_##i); true)

// N represents a+b*phi. R represents a + b*sqrt(disc[d]).
struct N{
    I a,b;
    bool zero() const{return !a&&!b;}
    auto operator<=>(const N&) const=default;
};
N operator+(N x,N y){return {x.a+y.a,x.b+y.b};}
N operator-(N x,N y){return {x.a-y.a,x.b-y.b};}
N operator*(N x,N y){return {x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b};}
N conj(N x){return {x.a+x.b,-x.b};}
struct V{
    N x,y,z;
    bool zero()const{return x.zero()&&y.zero()&&z.zero();}
    auto operator<=>(const V&) const=default;
};
V operator-(V x,V y){return {x.x-y.x,x.y-y.y,x.z-y.z};}
V operator*(N a,V x){return {a*x.x,a*x.y,a*x.z};}
V dual(V x){return {N{0,1}*x.x,N{1,1}*x.y,x.z};}
N dot(V x,V y){return x.x*y.x+x.y*y.y+x.z*y.z;}
V cross(V x,V y){return {x.y*y.z-x.z*y.y,x.z*y.x-x.x*y.z,x.x*y.y-x.y*y.x};}

N disc[5];
V normal[13];
struct R{
    int d;
    V a,b;
    bool zero()const{return a.zero()&&b.zero();}
    auto operator<=>(const R&)const=default;
};
R turn(int p,R x){
    V n=normal[p];
    return {x.d,cross(n,dual(x.a)),x.d?cross(n,dual(x.b)):V{}};
}
bool perp(R x,R y){
    // Each non-ground-field ray has a unique ground-field neighbour.
    // Rays in different quadratic fields cannot meet.
    if(x.d&&y.d&&x.d!=y.d)return false;
    auto s=dual(x.a);
    N q=dot(s,y.a);
    if(!x.d)return q.zero()&&(!y.d||dot(s,y.b).zero());
    auto t=dual(x.b);
    if(!y.d)return q.zero()&&dot(t,y.a).zero();
    return (q+disc[x.d]*dot(t,y.b)).zero()&&(dot(s,y.b)+dot(t,y.a)).zero();
}
bool perp(R x,int p){
    return dot(x.a,normal[p]).zero()&&(!x.d||dot(x.b,normal[p]).zero());
}
I gcd2(I x,I y){
    if(y<0)y=-y;
    while(y){I z=x%y;x=y;y=z;}
    return x;
}
// Clear the first nonzero coordinate by two successive conjugations,
// then make the twelve integers primitive, fixing overall sign.
R canonical(R x){
    N a=x.a.x,b=x.b.x;
    if(a.zero()&&b.zero()){a=x.a.y;b=x.b.y;}
    if(a.zero()&&b.zero()){a=x.a.z;b=x.b.z;}
    assert(!a.zero()||!b.zero());
    if(x.d){
        auto h=conj(a*a-disc[x.d]*b*b);
        x={x.d,h*(a*x.a-(disc[x.d]*b)*x.b),h*(a*x.b-b*x.a)};
        assert(!x.b.zero());
    }else x.a=conj(a)*x.a;
    I t=0,j=0;
    for(N k:{x.a.x,x.a.y,x.a.z,x.b.x,x.b.y,x.b.z}){
        if(!j)j=k.a?k.a:k.b;
        t=gcd2(gcd2(t,k.a),k.b);
    }
    assert(t);
    if(j<0)t=-t;
    for(N *k:{&x.a.x,&x.a.y,&x.a.z,&x.b.x,&x.b.y,&x.b.z}){
        k->a/=t;k->b/=t;
    }
    return x;
}

map<R,int> label;
vector<R> rays;
vector<M> support;
int intern(R x){
    x=canonical(x);
    auto [it,fresh]=label.emplace(x,(int)rays.size());
    if(fresh){
        rays.push_back(x);
        M s=0;
        for(int p=0;p<13;++p)if(perp(x,p))s|=bit(p);
        support.push_back(s);
    }
    return it->second;
}
Set mergeSets(const Set& x,const Set& y){
    Set z;
    set_union(x.begin(),x.end(),y.begin(),y.end(),back_inserter(z));
    return z;
}
bool contains(const Set& x,int i){
    return binary_search(x.begin(),x.end(),i);
}
vector<Set> groups;
// In graph masks, local bit i names global ray v[i]. The first
// thirteen bits are the poles in both numbering systems.
struct Graph{
    Set v;
    M full;
    M adj[31]{};
    vector<M> triples;
    Graph(const Set& k){
        for(int i=0;i<13;++i)v.push_back(i);
        v.insert(v.end(),k.begin(),k.end());
        int m=v.size();
        assert(m<=31);
        full=bit(m)-1;
        for(int j=0;j<m;++j)for(int i=0;i<j;++i){
            bool edge=(i<13?(support[v[j]]&bit(i))!=0:perp(rays[v[i]],rays[v[j]]));
            if(!edge)continue;
            each(a,adj[i]&adj[j])triples.push_back(bit(i)|bit(j)|bit(a));
            adj[i]|=bit(j);adj[j]|=bit(i);
        }
    }
    template<class Callback>
    bool colour(M available, M chosen,Callback& callback)const{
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
    bool extend(M chosen,Callback& callback)const{
        M mask=full&~poles;
        each(i,chosen)mask&=~adj[i];
        return colour(mask,chosen,callback);
    }
};

long long nodes[19],walks[5],seeds[19],adds[19];
// Enumerate positions forced to be present if the given colouring
// fails and at most four whole pairs are active.
struct Paths{
    const Set& K;
    M active;
    int space,start,m,mand;
    Set selected;
    vector<R> root;
    R positions[8],history[5];
    Options rows;
    Paths(const Graph& graph,const Set& known,M chosen)
        :K(known),active(poles&~chosen),space(cap-(int)known.size()){
        each(i,chosen)selected.push_back(graph.v[i]);
        // The remaining sources are unselected-edge completions.
        // Count these optional rays only on paths using them.
        mand=selected.size();
        set<int> optional;
        each(i,graph.full&~chosen){
            each(a,graph.adj[i]&active){
                if(i<13&&a>=i)continue;
                int v=intern(turn(a,rays[graph.v[i]]));
                if(v>=13&&!contains(K,v))optional.insert(v);
            }
        }
        selected.insert(selected.end(),optional.begin(),optional.end());
        m=selected.size();
        for(int i:selected)root.push_back(rays[i]);
    }
    void put(int end,int len){
        if(2*len+(start>=mand)+(end>=mand)>space)return;
        Set t;
        if(start>=mand)t.push_back(selected[start]);
        if(end>=mand)t.push_back(selected[end]);
        for(int i=0;i<2*len;++i){
            int a=intern(positions[i]);
            if(a<13||contains(K,a))return;
            t.push_back(a);
        }
        sort(t.begin(),t.end());
        if(adjacent_find(t.begin(),t.end())!=t.end())return;
        rows.push_back(move(t));
    }
    void path(int j,M forbidden){
        ++walks[j];
        R v=history[j];
        if(j){
            for(int i=0;i<j;++i)if(perp(history[i],v)){put(-1,j);return;}
        }
        // Stop at a clash with a mandatory source. Continue past an
        // optional one because it may be absent from the completion.
        for(int b=0;b<m;++b)if(b!=start&&perp(root[b],v)){
            put(b,j);
            if(b<mand)return;
        }
        if(j>=4||2*j+2+(start>=mand)>space)return;
        each(a,active&~forbidden){
            if(perp(v,a))continue;
            R x=turn(a,v);
            if(x.zero())continue;
            // If x is perpendicular to a second pole p adjacent to
            // a, then y would be p. Neither endpoint may be a pole.
            bool pole=false;
            each(p,support[a])if(perp(x,p)){pole=true;break;}
            if(pole)continue;
            R y=turn(a,x);
            positions[2*j]=x;positions[2*j+1]=y;
            history[j+1]=y;
            path(j+1,support[a]|bit(a));
        }
    }
    Options options(){
        for(start=0;start<m;++start)if((start>=mand)<=space){
            history[0]=root[start];
            // At a pole sharing a common neighbour p in P with
            // the source, the first endpoint would be p.
            M f=0;
            each(p,support[selected[start]])f|=support[p];
            path(0,f);
        }
        sort(rows.begin(),rows.end());
        rows.erase(unique(rows.begin(),rows.end()),rows.end());
        sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.size()<b.size();});
        return move(rows);
    }
};
vector<M> colours;
M mask(string w){
    M m=0;
    for(char c:w)m|=bit(c-'a');
    return m;
}
// The initial state contains every outside basis and every pair
// of overlapping mixed pairs actually present. They cannot arise anew.
bool earlier(const Set& k,const Set& extra){
    for(auto& g:groups){
        bool all=true,newer=false;
        for(int p:g){
            if(contains(k,p))continue;
            if(!contains(extra,p)){all=false;break;}
            newer=true;
        }
        if(all&&newer)return true;
    }
    return false;
}
struct vecHash{
    size_t operator()(const Set& a)const noexcept{
        size_t k=0;
        for(int v:a)k=(k*1000003)^v;
        return k;
    }
};
unordered_set<Set,vecHash> visited;
void report(){
    cerr<<"rays "<<rays.size()<<" nodes";
    for(int i=3;i<=cap;++i)cerr<<" "<<nodes[i];
    cerr<<" paths";
    for(auto w:walks)cerr<<" "<<w;
    cerr<<"\n";
}
void solve(const Set& K){
    int k=K.size(), m=(cap-k)/2;
    if(k<=12&&!visited.insert(K).second)return;
    ++nodes[k];
    Graph H(K);
    Options result;
    M cover=0;
    int count=0;
    bool chosen=false;
    // For m <= 4 a single colouring suffices. For m > 4 collect
    // colourings covering P, then use the averaging test below.
    for(M c:colours){
        M s=0;
        auto found=[&](M z){s=z;return true;};
        if(!H.extend(c,found))continue;
        if(k==cap)return;
        if(m<=4){
            Options opts=Paths(H,K,s).options();
            if(opts.empty())return;
            if(!chosen||opts.size()<result.size())result=move(opts);
            chosen=true;
            if(result.size()<=1||++count>=3)break;
        }else if(c&~cover){
            Options opts=Paths(H,K,s).options();
            result.insert(result.end(),opts.begin(),opts.end());
            cover|=c;
            ++count;
            if(cover==poles)break;
        }
    }
    if(m>4){
        // Some choice hits at least ceil(m/count) of the m poles,
        // counting repetitions and padding a shorter list.
        if(cover!=poles||count*(m-5)>=m){
            cerr<<"cover fail "<<cover<<" at "<<m<<" with "<<count<<" colours\n";
            for(int i:K)cerr<<i<<" ";
            cerr<<"\n";
            assert(false);
        }
        sort(result.begin(),result.end());
        result.erase(unique(result.begin(),result.end()),result.end());
    }else if(!chosen){
        cerr<<"uncolourable\n";
        for(int i:K)cerr<<i<<" ";
        cerr<<"\n";
        assert(false);
    }
    adds[k]+=result.size();
    if(k<=3)cerr<<"initial "<<result.size()<<"\n";
    for(auto &extra:result){
        assert(!extra.empty());
        if(earlier(K,extra))continue;
        solve(mergeSets(K,extra));
    }
}
R readRay(int d){
    R x{};
    x.d=d;
    for(N* k:{&x.a.x,&x.a.y,&x.a.z,&x.b.x,&x.b.y,&x.b.z}){
        int a,b;cin>>a>>b;assert(cin);
        *k={a,b};
    }
    return x;
}
void setup(){
    for(int i=0;i<13;++i){
        R x=readRay(0);
        normal[i]=dual(x.a);
        rays.push_back(x);
        label[x]=i;
    }
    for(int i=0;i<13;++i){
        M a=0;
        for(int j=0;j<13;++j)if(perp(rays[i],j))a|=bit(j);
        support.push_back(a);
    }
    for(int d=0;d<5;++d){
        int a,b,m;cin>>a>>b>>m;assert(cin);
        disc[d]={a,b};
        assert(!d?m==20:m==4);
        for(int t=0;t<m;++t){
            Set g;
            for(int i=0;i<3;++i)g.push_back(intern(readRay(d)));
            sort(g.begin(),g.end());
            for(int j=0;j<3;++j) {
                assert(g[j]>=13&&popcount(support[g[j]])==1);
                assert(perp(rays[g[j]],rays[g[(j+1)%3]]));
            }
            groups.push_back(g);
        }
    }
    assert(disc[4].a==-3&&disc[4].b==4);
    set<int> D;
    for(int i=0;i<13;++i)for(int j=0;j<i;++j){
        int x=intern(turn(i,rays[j]));
        if(x<13||!D.insert(x).second)continue;
        assert(support[x]==(bit(i)|bit(j)));
        if(support[i]&bit(j))continue;
        Set g={x,intern(turn(i,rays[x])),intern(turn(j,rays[x]))};
        sort(g.begin(),g.end());
        groups.push_back(g);
    }
    assert(groups.size()==43&&D.size()==18);
    Graph P({});
    for(string w:{"abcdg","fikl","ehjm","efhi","bcik","adhj","bcgm","adgl","cdg"})colours.push_back(mask(w));
    int q=0;
    for(M s=0;s<=poles;++s){
        bool valid=true;
        for(M t:P.triples)valid&=(t&s)!=0;
        each(i,s)valid&=!(s&P.adj[i]);
        if(valid){
            ++q;
            if(find(colours.begin(),colours.end(),s)==colours.end())colours.push_back(s);
        }
    }
    assert(q==30&&colours.size()==30);
}
// Try all possible unions of groups, beginning with at least one
// basis from the final row of 106. Extra, nonmaximal states are safe.
void initial(Set k,int a){
    ++seeds[k.size()];
    solve(k);
    if(k.size()+1>cap)return;
    for(int j=a;j<(int)groups.size();++j){
        Set u=mergeSets(k,groups[j]);
        if(u.size()<=cap&&u!=k)initial(move(u),j+1);
    }
}
int main(){
    setup();
    rotate(groups.begin(),groups.begin()+32,groups.begin()+36);
    for(int j=0;j<4;++j){
        initial(groups[j],j+1);
        report();
    }
    cout<<"known seeds nodes options\n";
    for(int i=3;i<=cap;++i)cout<<i<<" "<<seeds[i]<<" "<<nodes[i]<<" "<<adds[i]<<"\n";
}
