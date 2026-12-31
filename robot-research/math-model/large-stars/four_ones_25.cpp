// 057zzp. Four forced ones of multiplicity at least two,
// each mate of a forced one having degree at most four, on 25 real rays.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
constexpr int n=25;
vector<int> profile;

struct Summary{
    uint64_t stars=0,shapes=0,nodes=0,raw=0,angles=0,open=0;
    void print() {
        cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<" stars "<<stars<<" shapes "<<shapes<<" nodes "<<nodes<<" raw "<<raw<<" angles "<<angles<<" open "<<open<<endl;
    }
} stats;

struct Solver {
    static constexpr Mask N=bit(n)-1;
    Mask F,Z,companions=0,loose=0;
    int m,f;
    vector<Mask> triples,rows;
    vector<pair<int,int>> twins;
    Mask base[n]{};
    Solver(const Graph& g,int m,int f):F(bit(f)-1),Z((bit(m)-1)^F),m(m),f(f) {
        ++stats.shapes;
        for(int i=0;i<n;i++) {
            base[i]=g[i];
            for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask k=g[i]&g[j]&(bit(j)-1);
                if(k)triples.push_back(bit(i)|bit(j)|k);
            }
            for(int j=0;j<i;j++)
                if((j<f)==(i<f) && (j<m)==(i<m) && !((g[i]^g[j])&~(bit(i)|bit(j))))
                    twins.emplace_back(i,j);
        }
        for(Mask t:triples) {
            Mask p=0;
            for(Mask z=t;z;z&=z-1)if(size_of(g[first(z)])==2)p|=bit(first(z));
            if(size_of(p)>=2)companions|=p;
            if(t==p)loose|=p;
        }
        vector<Mask> good;
        colour(g,F,Z,good);
        if(!feasible(good))return;
        colour(g,0,0,rows);
        visit(g,rows,good,Graph{});
    }
    void colour(const Graph& g,Mask y,Mask x,vector<Mask>& out) {
        Mask q=0;
        for(Mask t:triples)if(!(t&y)) {
            Mask a=t&~x;
            if(!a)return;
            if(!q||size_of(a)<size_of(q))q=a;
        }
        if(!q){
            if(&out!=&rows || (y&F)!=F)out.push_back(y);
            return;
        }
        for(Mask p=q;p;p&=p-1){
            int i=first(p);
            colour(g,y|bit(i),x|g[i],out);
        }
    }
    bool feasible(const vector<Mask>& good)const{
        Mask common=N;
        for(Mask s:good)common&=s;
        return common==F;
    }
    // A real extra edge has endpoints together in a surviving bad
    // colouring. Rows containing all forced ones are tracked separately.
    void visit(const Graph& g,const vector<Mask>& bad,const vector<Mask>& good, Graph ban){
        ++stats.nodes;
        Mask possible=0;
        Graph edge{};
        for(int i=0;i<n;i++){
            int d=size_of(g[i]);
            if((Z&bit(i)) && d==4)continue;
            int room=n-1;
            for(Mask a=g[i];a;a&=a-1)room-=max(3,size_of(g[first(a)]))-1;
            if(room<2*(3-min(3,d)))return;
            if(room<2)continue;
            Mask q=neighbours(g,g[i]);
            edge[i]=N&~(bit(i)|g[i]|q|neighbours(g,q)|ban[i]);
            if(i<f)edge[i]&=~F;
            possible|=bit(i);
        }
        Graph together{};
        for(Mask s:bad)for(Mask a=s;a;a&=a-1)together[first(a)]|=s;
        for(int i=0;i<n;i++)edge[i]&=possible&together[i];
        for(auto[i,j]:twins){
            Mask q=((g[i]^g[j])|edge[i]|edge[j])&~(bit(i)|bit(j));
            Mask b=q&-q;
            if((g[j]&b)&&!(b&(g[i]|edge[i])))return;
        }
        int pivot=-1,low=999;
        Mask partners=0,row=0;
        // A loose cubic ray may not point to F or Z by 057zzo.
        for(int i=f;i<n;i++) {
            int d=size_of(g[i]);
            bool extra=(loose&bit(i)) && !((g[i]&~base[i])&~(F|Z)) && d<4;
            if(d>=3 && !extra) continue;
            Mask c=edge[i];
            if(!c)return;
            if(extra && d==2 && !(c&~(F|Z)) && size_of(c)<2)return;
            if(size_of(c)<low){
                low=size_of(c);
                pivot=i;
                partners=c;
            }
        }
        // A private slot with another private companion needs an extra
        // contact even when enforcing any one forced value separately.
        for(Mask a=companions;a;a&=a-1) {
            int i=first(a);
            Mask x=g[i]&~base[i];
            for(Mask p=F;p;p&=p-1) {
                int j=first(p);
                if(x&~bit(j))continue;
                Mask c=0;
                for(Mask s:bad)if((s&bit(i))&&!(s&bit(j)))c|=s;
                c&=edge[i];
                if(!c)return;
                if(size_of(c)<low){
                    low=size_of(c);
                    pivot=i;
                    partners=c;
                }
            }
        }
        for(Mask s:bad){
            int a=0;
            for(Mask p=s;p&&a<low;p&=p-1)a+=size_of(edge[first(p)]&p);
            if(!a)return;
            if(a<low){low=a;pivot=-1;row=s;}
        }
        if(low==999){
            ++stats.raw;
            if(!Search::strict(g,n))return;
            ++stats.angles;
            cosine::Test test;
            for(int d:{1,8,34})if(test.refuted(n,g.data(),d))return;
            ++stats.open;
            cout<<n<<" "<<f<<" "<<m;
            for(int i=0;i<n;i++)cout<<" "<<g[i];
            cout<<endl;
            return;
        }
        for(Mask p=pivot<0?row:bit(pivot);p;p&=p-1) {
            int i=first(p);
            for(Mask q=edge[i]&(pivot<0?p:partners);q;q&=q-1) {
                int j=first(q);
                Graph h=g;
                link(h,i,j);
                Mask e=bit(i)|bit(j);
                vector<Mask> a,b;
                for(Mask s:good)if((s&e)!=e)b.push_back(s);
                if(feasible(b)){
                    a.reserve(bad.size());
                    for(Mask s:bad)if((s&e)!=e)a.push_back(s);
                    visit(h,a,b,ban);
                }
                link(ban,i,j);
            }
        }
    }
};
// Residual graphs. Insert their triangles first, then pair edges
// to be completed later by a mate occurring once in the stars.
struct Type {
    Graph g;
    vector<pair<int,int>> pairs;
    int bases;
    vector<Mask> good;
};
struct Shapes {
    int m,limit;
    set<Graph> seen;
    vector<Type> forms;
    void assign(const Graph& g,Mask y,Mask x,const vector<Mask>& contexts,vector<Mask>& out) {
        for(Mask t:contexts)if(!(t&y)) {
            for(Mask s=t&~x;s;s&=s-1) {
                int i=first(s);
                assign(g,y|bit(i),x|g[i],contexts,out);
            }
            return;
        }
        out.push_back(y);
    }
    void visit(const Graph& g,int t,int l,int p) {
        if(!seen.insert(key(g,l)).second)return;
        if(!Search::strict(g,l))return;
        if(l==m){
            Type r;
            vector<Mask> contexts;
            for(int i=1;i<m;i++)for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask y=g[i]&g[j];
                if(y && y<bit(j))contexts.push_back(bit(i)|bit(j)|y);
                if(!y){r.pairs.emplace_back(i,j);contexts.push_back(bit(i)|bit(j));}
            }
            assert(int(r.pairs.size())==p && int(contexts.size())==t+p);
            assign(g,0,0,contexts,r.good);
            Mask common=bit(m)-1;
            for(Mask q:r.good)common&=q;
            if(common)return;
            r.g=g;
            r.bases=t+p;
            forms.push_back(std::move(r));
        }
        Mask far[25]{};
        for(int i=0;i<m;i++) {
            Mask w=bit(i);
            for(int j=0;j<3;j++)w|=neighbours(g,w);
            far[i]=(bit(m)-bit(i))&~w;
        }
        for(int i=0;i<=l && i<m;i++){
            int u=max(i+1,l);
            for(Mask a=far[i]&(bit(u+1)-1);a;a&=a-1){
                int j=first(a),v=max(u,j+1);
                Graph h=g;
                link(h,i,j);
                if(p<limit)visit(h,t,v,p+1);
                if(!p)for(Mask q=far[i]&far[j]&(bit(v+1)-1);q;q&=q-1){
                    Graph z=h;
                    int k=first(q);
                    link(z,i,k);link(z,j,k);
                    visit(z,t+1,max(v,k+1),0);
                }
            }
        }
    }
    Shapes(int m,int limit):m(m),limit(limit) {visit(Graph{},0,0,0);}
};
// Assign the residual pair edges to different private mates.
struct Overlay {
    Graph star;
    int m,r,f;
    Mask Z,P,F;
    map<Mask,Mask> orbit;
    vector<array<int,n>> maps;
    void symmetries() {
        vector<int> p(f);
        iota(p.begin(),p.end(),0);
        // Some automorphisms preserving F and the pattern of shared mates.
        do {
            bool valid=true;
            array<int,n> a{};
            iota(a.begin(),a.end(),0);
            for(int i=0;i<f;i++) {
                a[i]=p[i];
                if(size_of(star[i])!=size_of(star[p[i]]))valid=false;
            }
            if(!valid)continue;
            for(Mask q=Z&~P;q;q&=q-1) {
                int i=first(q);
                Mask y=star[i]&F;
                Mask x=star[a[first(y)]]&star[a[first(y&(y-1))]];
                if(!x){valid=false;break;}
                a[i]=first(x);
            }
            if(!valid)continue;
            for(Mask q=P;q;q&=q-1){
                int i=first(q);
                if(star[i]&P)continue;
                int x=first(star[i]&F),j=first(star[i]&Z);
                Mask h=star[a[x]]&star[a[j]];
                if(!(h&P)){valid=false;break;}
                a[i]=first(h);
            }
            if(!valid)continue;
            for(int i=0;i<f;i++){
                Mask w=star[i]&P,v=star[a[i]]&P;
                while(w) {
                    int j=first(w);
                    if(!(star[j]&P)){w&=w-1;continue;}
                    while(v&&!(star[first(v)]&P))v&=v-1;
                    if(!v){valid=false;break;}
                    int k=first(v);
                    a[j]=k;
                    a[first(star[j]&P)]=first(star[k]&P);
                    w&=~(bit(j)|star[j]);
                    v&=~(bit(k)|star[k]);
                }
            }
            if(!valid)continue;
            Mask used=0;
            for(int i=0;i<m;i++){
                if(used&bit(a[i]))valid=false;
                used|=bit(a[i]);
                for(Mask q=star[i];q;q&=q-1)if(!(star[a[i]]&bit(a[first(q)])))valid=false;
            }
            if(valid)maps.push_back(a);
        }while(f<=5 && next_permutation(p.begin(),p.end()));
        // Swaps at a centre.
        for(int i=0;i<f;i++)for(Mask s=star[i]&P;s;s&=s-1){
            int x=first(s);
            if(!(star[x]&P))continue;
            array<int,n> a{};
            iota(a.begin(),a.end(),0);
            int y=first(star[x]&P);
            swap(a[x],a[y]);
            maps.push_back(a);
            swap(a[x],a[y]);
            for(Mask t=s&(s-1);t;t&=t-1){
                int z=first(t);
                if(z==y || !(star[z]&P))continue;
                int w=first(star[z]&P);
                swap(a[x],a[z]);swap(a[y],a[w]);
                maps.push_back(a);
                swap(a[x],a[z]);swap(a[y],a[w]);
            }
        }
    }

    Mask choices(Mask used){
        if(auto it=orbit.find(used);it!=orbit.end())return it->second;
        Mask may=P&~used;
        for(auto& a:maps){
            bool fixed=true;
            for(Mask s=used;s;s&=s-1)if(a[first(s)]!=first(s))fixed=false;
            if(fixed)for(Mask s=may;s;s&=s-1)if(a[first(s)]<first(s))may^=bit(first(s));
        }
        return orbit[used]=may;
    }
    const Type* tp;
    void attach(const Graph& g,Mask used,int d){
        if(d==int(tp->pairs.size())) {
            if(!Search::strict(g,n))return;
            Solver(g,m,f);
            return;
        }
        auto [x,y]=tp->pairs[d];x+=m;y+=m;
        Mask z=g[x]|g[y];
        Mask block=neighbours(g,neighbours(g,z));
        for(Mask q=choices(used)&~block;q;q&=q-1){
            int i=first(q);
            Graph h=g;
            link(h,i,x);link(h,i,y);
            attach(h,used|bit(i),d+1);
        }
    }
    Overlay(const Graph& g,int m,int f,Mask privatez,int stars)
      :star(g),m(m),r(n-m),f(f),Z(bit(m)-bit(f)),P(privatez),F(bit(f)-1){
        static map<pair<int,int>,Shapes> cache;
        auto& types=cache.try_emplace({r,size_of(P)},r,size_of(P)).first->second;
        if(!types.forms.empty() && size_of(P)>1) symmetries();
        for(auto& a:maps) {
            Mask used=0;
            for(int i=0;i<m;i++) {
                assert(0<=a[i] && a[i]<m && (i<f)==(a[i]<f));
                assert(!(used&bit(a[i])));
                used|=bit(a[i]);
                for(Mask p=star[i];p;p&=p-1)assert(star[a[i]]&bit(a[first(p)]));
            }
        }
        for(auto& t:types.forms)if(t.bases+stars>=10){
            tp=&t;
            Graph h=star;
            for(int i=0;i<r;i++)h[m+i]=t.g[i]<<m;
            attach(h,0,0);
        }
    }
};
struct Build{
    int f,stars; Mask F;
    set<Graph> seen;
    explicit Build(int f):f(f),F(bit(f)-1){
        stars=accumulate(profile.begin(),profile.end(),0);
        grow(Graph{},0,0,f);
    }
    // Any switch from F to doubly used mates can be made without
    // changing values on the rest of the system, since they are saturated.
    bool free_switch(const Graph& g,const vector<Mask>& t,Mask yes,Mask no){
        for(Mask a:t)if(!(a&yes)) {
            for(Mask z=a&~no;z;z&=z-1){
                int i=first(z);
                if(free_switch(g,t,yes|bit(i),no|g[i]))return true;
            }
            return false;
        }
        return (F&yes)!=F;
    }
    // Build the stars in decreasing order of multiplicity.
    // Mark all forced rays with loops in the relabelling key.
    void grow(const Graph& g,int i,int p,int m){
        Graph h=g;
        for(int j=0;j<f;j++)h[j]|=bit(j);
        if(!seen.insert(key(h,m)).second)return;
        if(!p && i>=3) {
            if(!Search::strict(g,m))return;
            Mask privatez=0;
            vector<Mask> t;
            for(int j=f;j<m;j++)if(size_of(g[j])==2)privatez|=bit(j);
            for(int j=0;j<f;j++)for(Mask a=g[j];a;a&=a-1){
                int x=first(a);
                Mask y=g[j]&g[x];
                if(y<bit(x))t.push_back(bit(j)|bit(x)|y);
            }
            if(free_switch(g,t,F&~(bit(i)-1),privatez))return;
            if(i==f){
                assert(int(t.size())==stars);
                ++stats.stars;
                Overlay(g,m,f,privatez,stars);
                return;
            }
        }
        Mask candidates=0;
        for(int x=f;x<m;x++)if(size_of(g[x])==2)candidates|=bit(x);

        if(m<n)candidates|=bit(m);
        Mask z=bit(i);
        for(int d=0;d<3;d++)z|=neighbours(g,z);
        candidates&=~z;
        for(Mask a=candidates;a;a&=a-1){
            int x=first(a);
            Mask far=bit(x);
            for(int d=0;d<3;d++)far|=neighbours(g,far);
            Mask q=(a&(a-1))&~far;
            if(x==m&&m+1<n)q|=bit(m+1);
            for(;q;q&=q-1){
                int y=first(q);

                h=g;
                link(h,i,x);link(h,i,y);link(h,x,y);
                bool done=(p+1==profile[i]);
                grow(h,i+done,done?0:p+1,max(m,y+1));
            }
        }
    }
};
}
void classes(int f,int nleft,int maxval, int lo) {
    if(!nleft) {
        int h=accumulate(profile.begin(),profile.end(),0);
        if(h+f>n || 2*h+f>n+f*(f-1)/2)return;
        for(int a:profile)cerr<<a;
        cerr<<" start"<<endl;
        Build{f};
        stats.print();
        assert(stats.open==0);
        return;
    }
    for(int r=lo;r<=maxval;r++){
        profile.push_back(r);
        classes(f,nleft-1,r,lo);
        profile.pop_back();
    }
}
int main(int argc,char**argv){
    assert(argc==1 || argc==3);
    int a=argc>1?stoi(argv[1]):4;
    int b=argc>2?stoi(argv[2]):8;
    assert(4<=a && a<=b && b<=8);
    for(int i=a;i<=b;i++)classes(i,i,6,2);
}
