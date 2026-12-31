// 057zzi. The case of one geometric basis at the forced one.
// Reuse the full relabelling key and geometry tests of 051k.
#define main previous_degree_four_main
#include "../connectivity/degree_four.cpp"
#undef main

namespace {
constexpr int n=24,m=21,u=23;
constexpr Mask R=bit(m)-1;
struct Wing {
    Mask a,b;
    bool shared_a,shared_b;
    bool both() const { return shared_a && shared_b; }
    Mask all() const { return a|b; }
};
struct Totals {
    uint64_t total=0,eligible=0,go=0,nodes=0,raw=0,angles=0,unresolved=0;
    void report() const {
        cerr<<"total "<<total<<" eligible "<<eligible
            <<" go "<<go<<" nodes "<<nodes<<" raw "<<raw
            <<" angles "<<angles<<" unresolved "<<unresolved<<endl;
    }
} stats[3];

// Every vertex outside u has degree at least three. In the case
// of one or zero shared sides this holds in R alone.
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
// edges among the 21 residual rays. No further labels are assigned.
vector<Mask> branch[64];
struct Paint {
    Totals& count;
    Wing w;
    vector<pair<int,int>> twins;
    Mask base[m];
    void solve(const Graph& g,const vector<Mask>& a,Graph bans,int depth) {
        count.nodes++;
        Mask f[m],co[m]{},ca[m]{},cb[m]{};
        if(!capacity(g,w.both()?n:m,f)) return;
        for (Mask s:a) {
            for (Mask x=s; x; x&=x-1) {
                int i=first(x);
                co[i]|=s;
                if(!(s&w.a)) ca[i]|=s;
                if(!(s&w.b)) cb[i]|=s;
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
        // Without two shared sides test each missed side separately.
        // Extra edges to that side are immaterial when it is missed.
        for(int i=0;i<m;i++) {
            if(w.both()) {
                if (size_of(g[i])<3 && !offer(i,co[i])) return;
            } else {
                if (!(w.a&bit(i)) && size_of(g[i]&R&(~w.a|base[i]))<3 &&
                    !offer(i,ca[i])) return;
                if (!(w.b&bit(i)) && size_of(g[i]&R&(~w.b|base[i]))<3 &&
                    !offer(i,cb[i])) return;
            }
        }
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

    Paint(const Graph& g,Wing a,const vector<Mask>& rows,Mask isolated)
    : count(stats[a.shared_a+a.shared_b]),w(a) {
        ++count.total;
        if(!capacity(g,w.both()?n:m,nullptr))return;
        count.eligible++;
        vector<Mask> good;
        good.reserve(rows.size());
        for(Mask r:rows) {
            if(a.both()) {
                Mask f=r&a.all();
                if(!f)for(Mask p=isolated;p;p&=p-1)good.push_back(r|bit(first(p)));
                if(f && !(f&(f-1)))good.push_back(r);
            } else {
                if(a.shared_a && (r&a.a)==a.a)continue;
                if(!(r&a.a) || !(r&a.b))good.push_back(r);
            }
        }
        if (!Search::strict(g,n)) return;
        count.go++;
        for(int i=0;i<m;i++)base[i]=g[i]&R;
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

    Place(const Graph& g,int t) {
        Mask isolated=0;
        vector<Mask> sets[2];
        Mask far[m];
        if(!capacity(g,n,far) || !Search::strict(g,m)) return;
        for(int i=0;i<m;i++) {
            if (!g[i]) isolated|=bit(i);
            for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask k=g[i]&g[j]&(bit(j)-1);
                if(k)triples.push_back(bit(i)|bit(j)|k);
            }
        }
        assert(int(triples.size())==t);
        if(size_of(isolated)>2) return;
        build(g,0,0);
        for (int i=0; i<m; i++) {
            Mask near=neighbours(g,g[i]);
            for (int j=0; j<i; j++) if (!((g[i]|near)&bit(j))) {
                Mask p=bit(i)|bit(j);
                if ((p&isolated)==p)continue;
                sets[0].push_back(p);
                if (far[i]&bit(j)) sets[1].push_back(p);
            }
        }
        vector<pair<int,int>> twins;
        for(int i=0;i<m;i++)for(int j=0;j<i;j++)
            if(!((g[i]^g[j])&~(bit(i)|bit(j)))) twins.emplace_back(i,j);
        // Mode zero forbids each of two pairs at zero. Mode one
        // requires a single choice among all four contacts.
        for(int mode=0;mode<=1;mode++){
            if(!mode && (isolated||t<10||!capacity(g,m,far))) continue;
            vector<Mask> eligible[2];
            if(mode){
                eligible[1]=sets[1];
            }else{
                for(Mask a:sets[0]){
                    // Test the witnesses for missing a even before the
                    // opposite side and either shared status are known.
                    Mask possible=a;
                    bool allowed=true;
                    for(Mask s:rows)if(!(s&a)){
                        Mask hits=0;
                        for(Mask p=s;p;p&=p-1){
                            int i=first(p);
                            if(s&far[i])hits|=bit(i);
                        }
                        if(!hits){allowed=false;break;}
                        possible|=hits;
                    }
                    if(!allowed) continue;
                    bool ok=true;
                    for(Mask p=R&~possible;p;p&=p-1)
                        if(size_of(g[first(p)])<3)ok=false;
                    if(!ok) continue;
                    eligible[0].push_back(a);
                    if(far[first(a)]&a)eligible[1].push_back(a);
                }
            }
            for(int k=mode;k<=1;k++) {
                int l=mode;
                for(Mask a:eligible[k]) {
                    Mask ban=a|neighbours(g,a);
                    for(Mask b:eligible[l]) if(!(b&ban)){
                        if(isolated&~(a|b))continue;
                        if(k==l && a<b)continue;
                        bool keep=true;
                        for(auto [i,j]:twins)if(((a|b)&bit(j)) && !((a|b)&bit(i)))keep=false;
                        if(!keep)continue;
                        Wing w{a,b,bool(k),bool(l)};
                        Graph q=g;
                        if(add(q,w,m)) Paint{q,w,rows,isolated};
                    }
                }
            }
        }
    }

    static bool add(Graph& h,Wing a,int v) {
        link(h,v,u);
        link(h,v+1,u);
        link(h,v,v+1);
        auto put=[&](int x,int y) {
            if ((neighbours(h,h[x])&h[y]) || (h[x]&bit(y))) return false;
            link(h,x,y);
            return true;
        };
        if (a.shared_a && !put(first(a.a),first(a.a&(a.a-1)))) return false;
        if (a.shared_b && !put(first(a.b),first(a.b&(a.b-1)))) return false;
        for (Mask i=a.a; i; i&=i-1) if (!put(v,first(i))) return false;
        for (Mask i=a.b; i; i&=i-1) if (!put(v+1,first(i))) return false;
        return true;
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
        if (t>=9 && z<=2) {
            assert(t<=15);
            ++covered[t];
            if (lo<=t && t<=hi) {
                Place{g,t};
                if (covered[t]%500==0)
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
        assert(9<=lo && lo<=hi && hi<=15);
        visit(Graph{},0);
        cerr<<"keys "<<seen.size()<<endl;
        for(int t=lo;t<=hi;t++) cerr<<"covers "<<t<<" "<<covered[t]<<endl;
        for(int d=0;d<=2;d++){
            cerr<<"shared "<<d<<" ";
            stats[d].report();
            assert(stats[d].unresolved==0);
        }
    }
};

int main(int argc,char** argv) {
    assert(argc==1 || argc==3);
    Shape(argc==3?stoi(argv[1]):9,argc==3?stoi(argv[2]):15);
}
