// 093. The case of two required bases at a forced one on 24 rays.
// Reuse the full relabelling key and geometry tests of 051k.
#define main previous_degree_four_main
#include "../connectivity/degree_four.cpp"
#undef main

namespace {
constexpr int n=24,m=19,u=23;
int match=0, nt=0;
constexpr Mask R=bit(m)-1;
struct Wing {
    Mask a,b;
    bool shared_a,shared_b;
    bool both() const { return shared_a && shared_b; }
    Mask all() const { return a|b; }
};
struct Totals {
    uint64_t total=0,bad=0,eligible=0,done=0,go=0,nodes=0,raw=0,angles=0,unresolved=0;
    void report() const {
        cerr<<"total "<<total<<" bad "<<bad<<" eligible "<<eligible
            <<" done "<<done<<" go "<<go<<" nodes "<<nodes<<" raw "<<raw
            <<" angles "<<angles<<" unresolved "<<unresolved<<endl;
    }
} stats[3];

// All contacts to the four mates are already specified. It remains
// to block all choices by extra edges among the residual 19 rays.
struct Paint {
    Graph conf{};
    Mask adj[m];
    Mask core=0,private1=0;
    vector<Mask> ctx,rows;
    Totals& count;

    static void far(const Graph& g,Mask a[m]) {
        for (int i=0; i<m; i++) {
            Mask x=bit(i)|g[i];
            x|=neighbours(g,x);
            x|=neighbours(g,x);
            a[i]=R&~x;
        }
    }

    bool build(Mask yes,Mask no) {
        Mask best=0;
        for (Mask a:ctx) if (!(a&yes)) {
            Mask f=a&~no;
            if (!f) return true;
            if (!best || size_of(f)<size_of(best)) best=f;
        }
        if (best) {
            for (; best; best&=best-1) {
                int i=first(best);
                if (!build(yes|bit(i),no|conf[i])) return false;
            }
            return true;
        }
        for (Mask z=yes; z; z&=z-1) if (adj[first(z)]&z) {
            rows.push_back(yes);
            return true;
        }
        return false;
    }

    void solve(const Graph& g,const vector<Mask>& a,Graph free) {
        count.nodes++;
        Mask f[m],co[m]{};
        far(g,f);
        for(int i=0;i<m;i++)f[i]&=free[i];
        for (Mask s:a) for (Mask x=s; x; x&=x-1) co[first(x)]|=s;
        int pivot=-1,low=999;
        Mask row=0;
        for (int i=0; i<m; i++) if (size_of(g[i])<3+int((core>>i)&1)) {
            int k=size_of(f[i]&co[i]);
            if (!k) return;
            if (k<low) pivot=i,low=k;
        }
        for (Mask s:a) {
            int k=0;
            for (Mask t=s; t && k<low; t&=t-1) k+=size_of(f[first(t)]&t);
            if (!k) return;
            if (k<low) low=k,pivot=-1,row=s;
        }
        if (low==999) {
            count.raw++;
            if (!Search::strict(g,n) || !PhaseOrder(g,m,2).possible()) return;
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
            for (Mask y=f[i]&(pivot<0?x:co[i]); y; y&=y-1) {
                int j=first(y);
                Graph q=g;
                link(q,i,j);
                vector<Mask> b;
                b.reserve(a.size());
                Mask edge=bit(i)|bit(j);
                for (Mask s:a) if ((s&edge)!=edge) b.push_back(s);
                free[i]&=~bit(j);free[j]&=~bit(i);
                solve(q,b,free);
            }
        }
    }

    Paint(const Graph& g,Wing a,Wing b) : count(stats[a.both()+b.both()]) {
        if (++count.total%1000000==0) count.report();
        far(g,adj);
        for (int i=0; i<m; i++) {
            if (size_of(g[i])+size_of(adj[i])<3) {
                count.bad++;
                return;
            }
            conf[i]=g[i]&R;
            for (Mask z=g[i]&(bit(i)-1); z; z&=z-1) {
                int j=first(z);
                Mask x=g[i]&g[j]&(bit(j)-1);
                if (x) ctx.push_back(bit(i)|bit(j)|x);
            }
        }
        count.eligible++;
        for(Wing w:{a,b}) {
            if(!w.shared_a)private1|=w.a;
            if(!w.shared_b)private1|=w.b;
        }
        for(Mask C:ctx){
            unsigned z=0;
            for(Mask p=C;p;p&=p-1)if(size_of(g[first(p)]&R)==2)z|=bit(first(p));
            if(size_of(z)>=2)core|=z&private1;
        }
        for (Wing x:{a,b}) {
            if (x.both()) ctx.push_back(x.all());
            for (Mask z=x.a; z; z&=z-1) conf[first(z)]|=x.b;
            for (Mask z=x.b; z; z&=z-1) conf[first(z)]|=x.a;
        }
        if (!build(0,0)) return;
        count.done++;
        if (!Search::strict(g,n)) return;
        count.go++;
        Graph f{};f.fill(R);solve(g,rows,f);
    }
};

struct Place {
    const Graph& g;
    int t[m]{};
    Mask isolated=0;
    Mask twin[m]{},before[m]{};
    bool canon(Mask x,Mask used=0) const {
        for(Mask q=x;q;q&=q-1)if(before[first(q)]&~(x|used))return false;
        return true;
    }
    Mask low(Mask x)const{
        Mask r=0;
        for(Mask q=x;q;q&=q-1)r|=bit(first(twin[first(q)]&~r));
        return r;
    }
    vector<Wing> all,heavy;

    // A wing is one of the two bases through u. Its two sides are
    // the contact sets at the two mates, of sizes one or two.
    Place(const Graph& g) : g(g) {
        vector<Mask> contacts;
        for (int i=0; i<m; i++) {
            t[i]=size_of(g[i])/2;
            for(int j=0;j<m;j++)if(!((g[i]^g[j])&~bit(i)&~bit(j)))twin[i]|=bit(j);
            before[i]=twin[i]&(bit(i)-1);
            if (!g[i]) isolated|=bit(i);
            contacts.push_back(bit(i));
            for (int j=0; j<i; j++)
                if (t[i]+t[j]>=1 && !(g[i]&g[j]) && !(g[i]&bit(j)))
                    contacts.push_back(bit(i)|bit(j));
        }
        for (Mask a:contacts) for (Mask b:contacts) {
            if ((a&b) || (neighbours(g,a)&b)) continue;
            for (int j=0; j<=1; j++) for (int k=0; k<=j; k++) {
                if(j==k && a>b)continue;
                if (j+k<2 && (isolated&(a|b))) continue;
                if (!ok(a,j) || !ok(b,k)) continue;
                Wing z{a,b,bool(j),bool(k)};
                all.push_back(z);
                if (size_of(a|b)==4) heavy.push_back(z);
            }
        }
        for (Wing a:heavy) {
            if(size_of(isolated&~a.all())>2)continue;
            if(a.both()!=(match>0))continue;
            if(match==0&&nt==9&&!a.shared_a)continue;
            if (!a.both() && isolated) continue;
            if(!canon(a.a)||!canon(a.b,a.a))continue;
            Graph h=g;
            if(!add(h,a,m))continue;
            for (Wing b:all) {
                if(b.both()!=(match==2))continue;
                int shared=a.shared_a+a.shared_b+b.shared_a+b.shared_b;
                if(nt+shared<9)continue;
                if(match<2) {
                    if(nt+shared<10)continue;
                    if(shared>2*match && nt+shared<11)continue;
                }else if(nt<=6)continue;

                if ((a.all()&b.all()) || (isolated&~(a.all()|b.all()))) continue;
                if(!canon(b.a,a.all()) || !canon(b.b,a.all()|b.a)) continue;
                if((match==2||(!match&&size_of(b.all())==4)) && low(b.all())<a.all())continue;
                if (a.both() && !b.both() && (isolated&~a.all())) continue;
                Graph q=h;
                if(add(q,b,m+2)) Paint{q,a,b};
            }
        }
    }

    bool ok(Mask a,int shared) const {
        if (size_of(a)==1) return !shared;
        int i=first(a),x=first(a&(a-1));
        if (t[i]+t[x]<1) return false;
        return !shared || !(neighbours(g,g[i])&g[x]);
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


set<Graph> seen;
int number=0;
bool dump=false;
void visit(const Graph& g, int t=0) {
    if (!seen.insert(key(g,m)).second) return;
    if (t>=5 && count(g.begin(),g.begin()+m,0)<=4) {
        ++number;
        int isolated=count(g.begin(),g.begin()+m,0);
        if(dump){
            cout<<t<<" "<<isolated;
            for(int i=0;i<m;i++)cout<<" "<<g[i];
            cout<<"\n";
        }else if(t>=(match==0 ? 9 : match==1 ? 8 : 7) && isolated<=2*match && Search::strict(g,m)){
            nt=t;
            Place{g};
            if(number%20==0){cerr<<number<<" ";stats[match].report();}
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
}
int main(int argc,char** argv){
    if(argc!=2){
        cerr<<"Give number of double wings (0, 1, 2), or list for bare diagrams\n";
        return 2;
    }
    dump=string(argv[1])=="list";
    if(!dump){
        match=stoi(argv[1]);
        assert(0<=match && match<=2);
    }
    visit(Graph{});
    assert(seen.size()==3153 && number==3062);
    cerr<<"bare "<<seen.size()<<" listed "<<number<<endl;
    if(!dump)stats[match].report();
    cout.flush();assert(cout.good());
    return dump || !stats[match].unresolved ? 0 : 1;
}
