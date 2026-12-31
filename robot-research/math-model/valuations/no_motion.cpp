// Exclude a transcendental placement from a generating three-edge path.
#define KS_COST_LIBRARY
#include "../one-generator/census.cpp"
#include <numeric>
#include <vector>
#include <set>
#include <climits>
using namespace std;
using Pair = pair<int,int>;
struct TooLarge {};
using LL = long long;
struct Poly {
    map<Pair,LL> s;
    Poly() {}
    Poly(int x,int y,int c=1){ s[{x,y}]=c; }
    void add(const Poly& a,const Poly& b,int sign=1,int x=0,int y=0) {
        if(a.s.size()*b.s.size()>8192) throw TooLarge{};
        for(auto [i,c]:a.s) for(auto [j,d]:b.s) {
            Pair pos{i.first+j.first+x,i.second+j.second+y};
            if(pos.first+pos.second>96) throw TooLarge{};
            auto &v=s[pos];
            __int128 z= (__int128)c*d*sign+v;
            if(z>LLONG_MAX||z< -LLONG_MAX) throw TooLarge{};
            v=(LL)z;
        }
    }
    void finish() {
        for(auto it=s.begin();it!=s.end();) {
            if(it->second==0) it=s.erase(it); else ++it;
        }
    }
};
using Vec = array<Poly,3>;
// First variable weights axis 1, second weights axis 2.
Vec normal(const Vec &a,const Vec &b) {
    Vec out;
    int x=INT_MAX,y=x;LL g=0;
    for(int i=0;i<3;i++) {
        int j=(i+1)%3,k=(i+2)%3;
        out[i].add(a[j],b[k],1,i!=0,i!=1);
        out[i].add(a[k],b[j],-1,i!=0,i!=1);
        out[i].finish();
        for(auto [p,c]:out[i].s) {
            x=min(x,p.first);y=min(y,p.second);g=gcd(g,c);
        }
    }
    if(!g) return out;
    if(x||y||g>1) for(auto &t:out) {
        Poly q;
        for(auto [p,c]:t.s) q.s[{p.first-x,p.second-y}]=c/g;
        t.s.swap(q.s);
    }
    return out;
}
Poly dot(const Vec &a,const Vec &b) {
    Poly t;
    for(int i=0;i<3;i++) t.add(a[i],b[i],1,i==0,i==1);
    t.finish();
    return t;
}
Pair diff(Pair a,Pair b) {return {a.first-b.first,a.second-b.second};}
int det(Pair a,Pair b) {return a.first*b.second-a.second*b.first;}
using Edges=set<Pair>;
Edges long_edges(const Poly& q) {
    vector<Pair> points, hull;
    for(auto [p,c]:q.s) points.push_back(p);
    for(int k=0;k<2;k++) {
        int start=hull.size();
        for(auto p:points) {
            while(int(hull.size())>=start+2 && det(diff(hull.back(),hull[hull.size()-2]),diff(p,hull.back()))<=0)
                hull.pop_back();
            hull.push_back(p);
        }
        hull.pop_back();
        reverse(points.begin(),points.end());
    }
    Edges ans;
    for(int i=0;i<int(hull.size());i++) {
        Pair e=diff(hull[(i+1)%hull.size()],hull[i]);
        int g=gcd(e.first,e.second);
        if(g>=2) ans.emplace(e.first/g,e.second/g);
    }
    return ans;
}
bool surrounds(const Edges &e) {
    if(e.size()<3) return false;
    for(Pair a:e) {
        bool ok=false;
        for(Pair b:e) if(det(a,b)<0) {ok=true;break;}
        if(!ok) return false;
    }
    return true;
}
int check(const Graph& h,int a,int b,int x,int y,int &cost) {
    const auto &g=h.g;
    array<Vec,64> vec;
    Poly one(0,0),zero;
    vec[a]={one,zero,zero}; vec[b]={zero,one,zero};
    vec[x]={zero,one,one};vec[y]={one,zero,one};
    Mask r=bit(a)|bit(b)|bit(x)|bit(y);
    Edges e;
    bool started=false;
    try {
        while(r!=h.all) {
            Mask more=0;
            for(Mask t=h.all^r;t;t&=t-1) if(count(g[low(t)]&r)>=2) more|=t&-t;
            assert(more);
            Mask old=r;
            while(more) {
                int i=low(more);more&=more-1;
                Mask t=g[i]&old;int j=low(t);t&=t-1;int k=low(t);
                Vec v=normal(vec[j],vec[k]);
                if(v[0].s.empty()&&v[1].s.empty()&&v[2].s.empty()) {cost=count(r)+1;return 1;}
                vec[i]=std::move(v);
                for(t=(g[i]&r)&~(bit(j)|bit(k));t;t&=t-1) {
                    Poly q=dot(vec[i],vec[low(t)]);
                    if(q.s.empty()) continue;
                    bool pos=false,neg=false;
                    Pair hi{},lo{INT_MAX,INT_MAX};
                    for(auto [p,c]:q.s) {
                        pos|=c>0;neg|=c<0;
                        hi.first=max(hi.first,p.first);hi.second=max(hi.second,p.second);
                        lo.first=min(lo.first,p.first);lo.second=min(lo.second,p.second);
                    }
                    cost=count(r)+1;
                    if(!pos||!neg) return 1;
                    if(hi.first-lo.first<=1||hi.second-lo.second<=1) return 2;
                    auto f=long_edges(q);
                    if(!surrounds(f)) return 3;
                    if(!started){e=f;started=true;}
                    else for(auto it=e.begin();it!=e.end();) {
                        if(!f.count(*it)) it=e.erase(it);else ++it;
                    }
                    if(!surrounds(e)) return 4;
                }
                r|=bit(i);
            }
        }
        if(!started) {cost=h.n;return 5;}
    } catch (TooLarge&) {}
    return 0;
}
int test(const Graph& h,int&cost,int&tries) {
    const auto &g=h.g;
    bool path=false;
    for(int a=0;a<h.n;a++) for(Mask ta=g[a]&(bit(a)-1);ta;ta&=ta-1) {
        int b=low(ta);
        for(Mask tx=g[a]&~(bit(b)|g[b]);tx;tx&=tx-1) {
            int x=low(tx);
            for(Mask ty=g[b]&~(bit(a)|g[a]);ty;ty&=ty-1) {
                int y=low(ty);
                assert(!(g[x]&bit(y)));
                if(h.close(0,0,bit(a)|bit(b)|bit(x)|bit(y))!=h.all) continue;
                path=true;++tries;
                int k=check(h,a,b,x,y,cost);
                if(k) return k;
            }
        }
    }
    return path?6:0;
}
// Check the uncolourability hypothesis independently of the geometry.
bool colourable(const Graph &h, const vector<Mask>& bases, Mask on, Mask off) {
    Mask branch=0;
    for(Mask b:bases) if(!(b&on)) {
        Mask options=b&~off;
        if(!options)return false;
        if(!branch||count(options)<count(branch))branch=options;
    }
    if(!branch)return true;
    for(;branch;branch&=branch-1) {
        int i=low(branch);
        if(colourable(h,bases,on|bit(i),off|h.g[i]))return true;
    }
    return false;
}
void require_uncolourable(const Graph& h) {
    vector<Mask> bases;
    for(int i=0;i<h.n;++i)
        for(Mask r=h.g[i]&(bit(i)-1);r;r&=r-1) {
            int j=low(r);
            Mask m=h.g[i]&h.g[j]&(bit(j)-1);
            if(m)bases.push_back(bit(i)|bit(j)|m);
        }
    assert(!colourable(h,bases,0,0));
}
int main() {
    string s;
    map<int,int> counts,sizes;
    int tr=0;
    while(getline(cin,s)) {
        int cost=0,tries=0;
        Graph h(s); require_uncolourable(h);
        int k=test(h,cost,tries);
        ++counts[k];++sizes[cost];tr+=tries;
        if(!k||k==6)cout<<k<<" "<<s<<'\n';
    }
    for(auto [k,c]:counts)cerr<<k<<' '<<c<<"\n";
    for(auto [k,c]:sizes)cerr<<"size "<<k<<' '<<c<<"\n";
    cerr<<"tries "<<tr<<'\n';
}
