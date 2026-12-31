// 057zzm. Simultaneous zero on two perpendicular terminals
// through order 21. Outside their two stars the 19 other
// vertices form a system of triples and positive pairs.
#define main previous_degree_four_main
#include "../connectivity/degree_four.cpp"
#undef main

namespace {
constexpr int n=22,m=19,u=21;
constexpr Mask R=bit(m)-1;
struct Totals {
    uint64_t total=0,eligible=0,go=0,nodes=0,raw=0,angles=0,unresolved=0;
    void report() const {
        cerr<<"total "<<total<<" eligible "<<eligible
            <<" go "<<go<<" nodes "<<nodes<<" raw "<<raw
            <<" angles "<<angles<<" unresolved "<<unresolved<<endl;
    }
} stats[10];
int kmin,kmax;

// Every variable must still have degree at least three.
bool capacity(const Graph& g,int vertices,Mask *adj) {
    Mask live=bit(vertices)-1,available=0;
    for (int i=0; i<m; i++) {
        int room=vertices-1;
        Mask z=g[i]&live;
        for (Mask p=z; p; p&=p-1)
            room-=max(3,size_of(g[first(p)]&live))-1;
        if (room<2*(3-min(3,size_of(z)))) return false;
        if (!adj) continue;
        if (room>=2) available|=bit(i);
        Mask y=neighbours(g,g[i]);
        Mask q=bit(i)|g[i]|y|neighbours(g,y);
        adj[i]=room<2 ? 0 : R&~q;
    }
    if (adj) for (int i=0; i<m; i++) adj[i]&=available;
    return true;
}

// Full list of surviving rows at each depth. All additions are real
// edges among the 19 residual rays. No further labels are assigned.
vector<Mask> branch[64];
struct Paint {
    Totals& count;
    vector<pair<int,int>> twins;
    void solve(const Graph& g,const vector<Mask>& a,Graph bans,int depth) {
        count.nodes++;
        Mask f[m],co[m]{};
        if(!capacity(g,n,f))return;
        for (Mask s:a) {
            for (Mask x=s; x; x&=x-1) {
                int i=first(x);
                co[i]|=s;
            }
        }
        for(int i=0;i<m;i++)f[i]&=co[i]&~bans[i];
        for(auto [i,j]:twins) {
            Mask diff=((g[i]^g[j])|f[i]|f[j])&~(bit(i)|bit(j));
            Mask b=diff&-diff;
            if ((b&g[j]) && !(b&(g[i]|f[i])))return;
        }
        int pivot=-1,low=999;
        Mask row=0,partners=0;
        auto offer=[&](int i,Mask p) {
            p&=f[i];
            int k=size_of(p);
            if(k<low) pivot=i,low=k,partners=p;
            return k>0;
        };
        for(int i=0;i<m;i++)
            if (size_of(g[i])<3 && !offer(i,co[i])) return;
        for (Mask s:a) {
            int k=0;
            for (Mask t=s; t && k<low; t&=t-1) k+=size_of(f[first(t)]&t);
            if (!k) return;
            if (k<low) low=k,pivot=-1,row=s;
        }
        if (low==999) {
            count.raw++;
            if (!Search::strict(g,n) || !PhaseOrder(g,m,1).possible()) return;
            count.angles++;
            cosine::Test test;
            for (int d:{1,8,34}) if (test.refuted(n,g.data(),d)) return;
            count.unresolved++;
            for (int i=0; i<n; i++) cout<<g[i]<<' ';
            cout<<endl;
            return;
        }
        for (Mask x=pivot<0?row:bit(pivot); x; x&=x-1) {
            int i=first(x);
            for (Mask y=f[i]&(pivot<0?x:partners); y; y&=y-1) {
                int j=first(y);
                Graph q=g;
                link(q,i,j);
                assert(depth<64);
                auto& b=branch[depth];
                b.clear();
                b.reserve(a.size());
                Mask edge=bit(i)|bit(j);
                for (Mask s:a) if ((s&edge)!=edge) b.push_back(s);
                solve(q,b,bans,depth+1);
                link(bans,i,j);
            }
        }
    }

    void grow(vector<Mask>& good,const vector<Mask>& pairs,Mask isolated,Mask r,int j) {
        while(j<int(pairs.size())) {
            Mask p=pairs[j++];
            Mask x=r&p;
            if(x) {
                if(x==p) return;
                continue;
            }
            if(!(isolated&p))return;
            if((isolated&p)==p) grow(good,pairs,isolated,r|(p&-p),j);
            Mask z=isolated&p;
            r|=(z&(z-1)) ? z&(z-1) : z;
        }
        good.push_back(r);
    }

    Paint(const Graph& g,const vector<Mask>& pairs,const vector<Mask>& rows,Mask isolated)
    : count(stats[pairs.size()]) {
        ++count.total;
        if(!capacity(g,n,nullptr))return;
        count.eligible++;
        vector<Mask> good;
        good.reserve(rows.size());
        for(Mask r:rows)grow(good,pairs,isolated,r,0);
        if (!Search::strict(g,n)) return;
        count.go++;
        for(int i=0;i<m;i++)for(int j=0;j<i;j++)
            if (!((g[i]^g[j])&~(bit(i)|bit(j))))twins.emplace_back(i,j);
        solve(g,good,Graph{},0);
    }
};
struct Place {
    vector<Mask> rows,triples;
    void build(const Graph& g,Mask yes,Mask no){
        for(Mask t:triples)if(!(t&yes)){
            for(Mask z=t&~no;z;z&=z-1){
                int i=first(z);
                build(g,yes|bit(i),no|g[i]);
            }
            return;
        }
        rows.push_back(yes);
    }

    int t,k;
    Mask isolated=0;
    vector<pair<int,int>> twins;
    Mask eq[m]{};
    vector<Mask> pairs;

    Place(const Graph& g,int t):t(t) {
        Mask far[m];
        if(!capacity(g,n,far) || !Search::strict(g,m)) return;
        for(int i=0;i<m;i++) {
            if (!g[i]) isolated|=bit(i);
            for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask k=g[i]&g[j]&(bit(j)-1);
                if(k)triples.push_back(bit(i)|bit(j)|k);
            }
            for(int j=0;j<i;j++)if(!((g[i]^g[j])&~(bit(i)|bit(j)))){
                twins.emplace_back(i,j);
                eq[i]|=bit(j);
                eq[j]|=bit(i);
            }
        }
        assert(int(triples.size())==t);
        if(size_of(isolated)>12) return;
        build(g,0,0);
        support(g,isolated,R&~isolated);
    }

    // S consists of the endpoints of pair contexts. No other support
    // vertex can block an endpoint, apart from its own partner.
    void support(const Graph& g,Mask S,Mask todo) {
        int f=size_of(S);
        if(!(f&1) && f>=2*kmin && t+f/2>=10){
            bool keep=true;
            for(auto [i,j]:twins) if((S&bit(j)) && !(S&bit(i))) keep=false;
            if(keep){
                k=f/2;
                for(Mask a=(S-1)&S;a;a=(a-1)&S){
                    int j=size_of(a);
                    Mask b=S^a;
                    if((j&1) || j<k || j>m-2*k || (j==k && a<b)) continue;
                    bool test=true;
                    for(auto [x,y]:twins) if((a&bit(y)) && (b&bit(x))) test=false;
                    if(!test)continue;
                    for(Mask w:{a,b}) {
                        Mask seen=0;
                        int d=0;
                        for(Mask p=w;p;p&=p-1) {
                            int i=first(p);
                            if(g[i]&seen)test=false;
                            seen|=g[i];
                            d+=max(1,size_of(g[i]));
                        }
                        if(d>m-2*k)test=false;
                    }
                    if(!test)continue;
                    Graph q=g;
                    link(q,m,u);
                    link(q,m+1,u);
                    link(q,m,m+1);
                    for(Mask p=a;p;p&=p-1)link(q,m,first(p));
                    for(Mask p=b;p;p&=p-1)link(q,m+1,first(p));
                    match(q,a,b);
                }
            }
        }
        if(f>=2*kmax)return;
        for(Mask p=todo;p;p&=p-1) {
            if(f+size_of(p)<2*kmin)return;
            int i=first(p);
            support(g,S|bit(i),(p&(p-1))&~g[i]);
        }
    }

    // Pair vertices within each terminal group. Keep the highest
    // partner sequence under swaps of twins in each group.
    void match(const Graph& g,Mask a,Mask b) {
        if(!a) {
            if(b)match(g,b,0);
            else Paint{g,pairs,rows,isolated};
            return;
        }
        int i=31-countl_zero(a);
        Mask z=a^bit(i),ban=neighbours(g,neighbours(g,g[i]));
        for(Mask p=z&~ban;p;p&=p-1) {
            int j=first(p);
            if(eq[j]&z&~(bit(j+1)-1))continue;
            bool keep=true;
            for(Mask q:pairs) {
                int x=31-countl_zero(q);
                if((eq[x]&bit(i)) && (g[x]&g[i]&(bit(m)|bit(m+1))) && first(q)<j)
                    keep=false;
            }
            if(!keep)continue;
            Graph h=g;
            link(h,i,j);
            pairs.push_back(bit(i)|bit(j));
            match(h,z^bit(j),b);
            pairs.pop_back();
        }
    }
};

}
struct Shape {
    set<Graph> seen;
    int lo,hi;
    unsigned covered[24]{};

    void visit(const Graph& g,int t) {
        for (int i=0; i<m; i++) if (size_of(g[i])>10) return;
        if (!seen.insert(key(g,m)).second) return;
        int z=count(g.begin(),g.begin()+m,0);
        if (t>=10-kmax && z<=2*kmax) {
            assert(t<=15);
            ++covered[t];
            if (lo<=t && t<=hi) {
                Place{g,t};
                if (covered[t]%50==0)
                    cerr<<double(clock())/CLOCKS_PER_SEC<<" t "<<t
                        <<" cover "<<covered[t]<<endl;
            }
        }
        Mask far[m];
        for (int i=0; i<m; i++) {
            Mask z=bit(i);
            for (int d=0; d<3; d++) z|=neighbours(g,z);
            far[i]=(bit(i)-1)&~z;
        }
        for (int i=2; i<m; i++) for (Mask y=far[i]; y; y&=y-1) {
            int j=first(y);
            for (Mask z=far[i]&far[j]; z; z&=z-1) {
                int l=first(z);
                Graph h=g;
                link(h,i,j);
                link(h,i,l);
                link(h,j,l);
                visit(h,t+1);
            }
        }
    }
    Shape(int low,int high) : lo(low),hi(high) {
        assert(4<=lo && lo<=hi && hi<=15);
        visit(Graph{},0);
        cerr<<"keys "<<seen.size()<<endl;
        for(int t=lo;t<=hi;t++) cerr<<"covers "<<t<<" "<<covered[t]<<endl;
        for(int k=kmin;k<=kmax;k++){
            cerr<<"pairs "<<k<<" ";
            stats[k].report();
            assert(!stats[k].unresolved);
        }
    }
};

int main(int argc,char** argv) {
    kmin=argc>1?stoi(argv[1]):2;
    kmax=argc>2?stoi(argv[2]):6;
    assert((argc==1 || argc==3) && 2<=kmin && kmin<=kmax && kmax<=6);
    Shape(4,15);
}
