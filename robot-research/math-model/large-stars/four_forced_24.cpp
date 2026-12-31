// 057zzw, 057zzag. At least three forced ones on 24 real rays.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
constexpr int n=24;

vector<int> profile;

struct Summary{
    uint64_t stars=0,shapes=0,starts=0,nodes=0,raw=0,angles=0,open=0;
    void print() {
        cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<" stars "<<stars<<" shapes "<<shapes<<" starts "<<starts<<" nodes "<<nodes<<" raw "<<raw<<" angles "<<angles<<" open "<<open<<endl;
    }
} stats;

struct Solver {
    static constexpr Mask N=bit(n)-1;
    Mask F,Z,companions=0, doubleP=0, bigF=0,priv=0; int mult[n]{};
    int m,f;
    vector<Mask> triples,rows;
    vector<pair<int,int>> twins;
    Mask base[n]{};
    Solver(const Graph& g,int m,int f):F(bit(f)-1),Z((bit(m)-1)^F),m(m),f(f) {
        ++stats.shapes;

        for(int i=0;i<n;i++) {
            base[i]=g[i];
            mult[i]=size_of(g[i])/2;
            if(mult[i]==1)priv|=bit(i);
            if(i<f && mult[i]>=3)bigF|=bit(i);
            for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask k=g[i]&g[j]&(bit(j)-1);
                if(k)triples.push_back(bit(i)|bit(j)|k);
            }
            for(int j=0;j<i;j++)
                if((j<f)==(i<f) && (j<m)==(i<m) && !((g[i]^g[j])&~(bit(i)|bit(j))))
                    twins.emplace_back(i,j);
        }
        if(triples.size()==11)
            for(Mask a=priv&F;a;a&=a-1)if(base[first(a)]&~priv)return;
        for(Mask t:triples) {
            Mask p=0;
            for(Mask z=t;z;z&=z-1)if(size_of(g[first(z)])==2)p|=bit(first(z));
            if(size_of(p)>=2)companions|=p;
        }
        for(Mask a=Z;a;a&=a-1){
            int i=first(a);
            if(size_of(base[i]&priv&F)==2)doubleP|=bit(i);
        }
        vector<Mask> good;
        colour(g,F,Z,good);
        if(!feasible(good))return;
        ++stats.starts;
        colour(g,0,0,rows);
        visit(g,rows,good,Graph{},0);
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
    void visit(const Graph& g,const vector<Mask>& bad,const vector<Mask>& good, Graph ban,Mask raised){
        ++stats.nodes;
        Mask possible=0;
        Graph edge{};
        for(int i=0;i<n;i++){
            int d=size_of(g[i]);
            if((F&g[i]) && d>=5)continue;
            int room=n-1;
            for(Mask a=g[i];a;a&=a-1)room-=max(3,size_of(g[first(a)]))-1;
            if(room<2*(3-min(3,d)))return;
            if(room<2)continue;
            Mask q=neighbours(g,g[i]);
            edge[i]=N&~(bit(i)|g[i]|q|neighbours(g,q)|ban[i]);
            if(i<f){
                edge[i]&=~F;
                for(Mask a=edge[i];a;a&=a-1)if(size_of(g[first(a)])>=5)edge[i]&=~bit(first(a));
            }
            if(d>=5)edge[i]&=~F;
            if(doubleP&bit(i))edge[i]&=bigF;
            if(!(bigF&bit(i)))edge[i]&=~doubleP;
            possible|=bit(i);
        }
        Graph together{};
        for(Mask s:bad)for(Mask a=s;a;a&=a-1)together[first(a)]|=s;
        for(int i=0;i<n;i++)edge[i]&=possible&together[i];
        // A fifth edge may be added at a mate only if its five
        // neighbours supply at least five pairs at three labels.
        Mask mayrise=raised;
        for(Mask q=Z&possible;q;q&=q-1) {
            int i=first(q),d=size_of(g[i]);
            if(d==4 && edge[i]) {
                int k=0,labels=0;
                for(Mask a=g[i];a;a&=a-1){
                    int j=first(a),r=mult[j]-int((base[i]>>j)&1);
                    k+=r;
                    labels+=(r>0);
                }
                for(Mask a=edge[i];a;a&=a-1){
                    int j=first(a);
                    if(k+mult[j]<5 || labels<2) {
                        edge[i]&=~bit(j);
                        edge[j]&=~bit(i);
                    }
                }
            }
            if(d+size_of(edge[i])>=5)mayrise|=bit(i);
        }
        for(auto[i,j]:twins){
            Mask q=((g[i]^g[j])|edge[i]|edge[j])&~(bit(i)|bit(j));
            Mask b=q&-q;
            if((g[j]&b)&&!(b&(g[i]|edge[i])))return;
        }
        int pivot=-1,low=999;
        Mask partners=0,row=0;
        // Each centre whose multiplicity differs from two needs
        // a degree-five mate, even for this thinned edge list.
        for(int p=0;p<f;p++)if(mult[p]!=2 && !(raised&base[p])){
            Mask c=base[p]&mayrise;
            if(!c)return;
            if(size_of(c)==1){
                int j=first(c);
                if(size_of(edge[j])<low){
                    low=size_of(edge[j]);pivot=j;partners=edge[j];
                }
            }
        }
        // A cubic ray cannot point to F, or, if in a basis with
        // another private ray, to a private mate by 057zzj.
        Mask blocked=F;
        for(Mask a=Z;a;a&=a-1)if(size_of(base[first(a)])==2)blocked|=bit(first(a));
        for(int i=0;i<n;i++) {
            int d=size_of(g[i]);
            bool extra=((companions&bit(i)) && !((g[i]&~base[i])&~blocked)) && d<4;
            if(d>=3 && !extra) continue;
            Mask c=edge[i];
            if(!c)return;
            if(extra && d==2 && !(c&~blocked) && size_of(c)<2)return;
            if(size_of(c)<low){
                low=size_of(c);
                pivot=i;
                partners=c;
            }
        }
        // A private slot outside F needs an extra
        // contact even when enforcing any one forced value separately.
        for(Mask a=(N&~F);a;a&=a-1) {
            int i=first(a);
            if(size_of(base[i])>2)continue;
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
        // A mate shared between private centres needs the extra
        // edge to a centre occurring in at least three bases.
        for(Mask q=doubleP;q;q&=q-1) {
            int i=first(q);
            if(g[i]&bigF)continue;
            Mask c=edge[i];
            if(!c)return;
            if(size_of(c)<low){low=size_of(c);pivot=i;partners=c;}
        }
        // Each active ray remains essential on prescribing a high neighbour.
        for(Mask q=raised;q;q&=q-1){
            int j=first(q);
            for(Mask a=priv&~g[j];a;a&=a-1) {
                int i=first(a);
                if(i==j)continue;
                if(g[i]&~(base[i]|g[j]))continue;
                Mask c=0;
                for(Mask s:bad)if((s&bit(i))&&(s&bit(j)))c|=s;
                c&=edge[i];
                if(!c)return;
                if(size_of(c)<low){low=size_of(c);pivot=i;partners=c;}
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
                Mask next=raised;
                Graph h=g;
                link(h,i,j);
                Mask e=bit(i)|bit(j);
                bool ok=true;
                for(int w:{i,j})if(size_of(h[w])==5 && (h[w]&F)) {
                    next|=bit(w);
                    int k=0,labels=0;
                    for(Mask a=h[w];a;a&=a-1){
                        int x=first(a),r=mult[x]-int((base[w]>>x)&1);
                        k+=r;
                        labels+=(r>0);
                    }
                    if(k<5 || labels<3)ok=false;
                }
                if(!ok)continue;
                vector<Mask> a,b;
                for(Mask s:good)if((s&e)!=e)b.push_back(s);
                if(feasible(b)){
                    a.reserve(bad.size());
                    for(Mask s:bad)if((s&e)!=e)a.push_back(s);
                    visit(h,a,b,ban,next);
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
        for(auto& t:types.forms)if(t.bases+stars>=11){
            tp=&t;
            Graph h=star;
            for(int i=0;i<r;i++)h[m+i]=t.g[i]<<m;
            attach(h,0,0);
        }
    }
};
// Relabel star patterns directly on the f centres. A repeated mate
// represents the edge to its unique other centre, a lone mate is 0.
struct Compact {
    using Word=uint64_t;
    using Key=array<Word,9>;
    using Colours=array<int,10>;
    int f;
    int count[10]{};
    unsigned char wing[10][5][2]{};
    Word row(int i,const Colours& c)const{
        Word w=0;
        for(int j=0;j<count[i];j++) {
            int a=c[wing[i][j][0]], b=c[wing[i][j][1]];
            Word x=min(a,b)*16+max(a,b)+1;
            int k=0;
            while(k<j && ((w>>(8*k))&255)<x)k++;
            Word lo=(Word(1)<<(8*k))-1;
            w=(w&lo)|((w&~lo)<<8)|(x<<(8*k));
        }
        return w;
    }
    Key key(Colours colours)const {
        for(;;){
            array<Word,10> value{};
            for(int i=1;i<=f;i++)value[i]=(Word(colours[i])<<48)|row(i,colours);
            bool updated=false;
            Colours fresh{};
            for(int i=1;i<=f;i++){
                int c=1;
                for(int j=1;j<=f;j++)c+=value[j]<value[i];
                fresh[i]=c;
                updated|=(c!=colours[i]);
            }
            if(!updated)break;
            colours=fresh;
        }
        Mask group=0;
        for(int i=1;i<=f;i++){
            int d=colours[i];
            Mask q=0;
            for(int j=1;j<=f;j++)if(d==colours[j])q|=bit(j);
            if(size_of(q)>1 && (!group || size_of(q)<size_of(group)))group=q;
        }
        if(!group){
            Key ans{};
            for(int i=1;i<=f;i++)ans[colours[i]-1]=row(i,colours);
            return ans;
        }
        Key best;
        best.fill(~Word(0));
        for(Mask q=group;q;q&=q-1) {
            int i=first(q);
            Colours diff=colours;
            diff[i]=f+1;
            best=min(best,key(diff));
            if(!count[i])break;
            // Skip a further centre under an actual transposition.
            Colours id{};
            iota(id.begin(),id.end(),0);
            for(Mask a=q&(q-1);a;a&=a-1){
                int j=first(a);
                Colours swap=id;
                std::swap(swap[i],swap[j]);
                bool yes=true;
                for(int k=1;k<=f;k++)if(row(k,swap)!=row(swap[k],id)) {
                    yes=false;break;
                }
                if(yes)q&=~bit(j);
            }
        }
        return best;
    }
    Compact(const Graph& g,int f):f(f){
        Mask F=bit(f)-1;
        for(int i=0;i<f;i++)for(Mask a=g[i];a;a&=a-1) {
            int x=first(a),y=first(g[i]&g[x]);
            if(x>y)continue;
            int j=count[i+1]++;
            assert(j<5);
            Mask b=g[x]&F&~bit(i),c=g[y]&F&~bit(i);
            wing[i+1][j][0]=b?first(b)+1:0;
            wing[i+1][j][1]=c?first(c)+1:0;
        }
    }
};

struct Build{
    int f,stars,big; Mask F;
    set<Compact::Key> compact;
    explicit Build(int f):f(f),F(bit(f)-1){
        big=count_if(profile.begin(),profile.end(),[](int r){return r>=3;});
        stars=accumulate(profile.begin(),profile.end(),0);
        grow(Graph{},0,0,f);
    }
    // Build the stars in decreasing order of multiplicity.
    // The compact key records which mates are repeated.
    void grow(const Graph& g,int i,int p,int m){
        Graph h=g;
        if(!compact.insert(Compact(g,f).key(Compact::Colours{})).second)return;
        if(!p && i>=2) {

            if(!Search::strict(g,m))return;
            if(i==f){
                Mask privatez=0;
                for(int j=f;j<m;j++)if(size_of(g[j])==2)privatez|=bit(j);
                if(f==4){
                    cosine::Test test;
                    if(test.refuted(m,g.data(),1))return;
                }
                ++stats.stars;
                Overlay(g,m,f,privatez,stars);
                return;
            }
        }
        Mask candidates=0;
        for(int x=f;x<m;x++)if(size_of(g[x])==2)candidates|=bit(x);

        // At most big mates can be shared by pairs of private
        // centres, including the ones yet to be placed.
        if(profile[i]==1){
            Mask slots=0;
            int pairs=0;
            for(int j=0;j<i;j++)if(profile[j]==1){
                pairs+=size_of(slots&g[j]);
                slots|=g[j];
            }
            if(pairs>big)return;
            if(m+2*(f-i)-size_of(candidates&~slots)-(big-pairs)>n)return;
            if(pairs==big)candidates&=~slots;
        }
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

                if(profile[i]==1){
                    int pairs=0;
                    Mask slots=bit(x)|bit(y);
                    for(int j=0;j<i;j++)if(profile[j]==1){
                        pairs+=size_of(slots&g[j]);
                        slots|=g[j];
                    }
                    if(pairs>big)continue;
                }
                h=g;
                link(h,i,x);link(h,i,y);link(h,x,y);
                bool done=(p+1==profile[i]);
                grow(h,i+done,done?0:p+1,max(m,y+1));
            }
        }
    }
};
}
void classes(int f,int nleft,int maxval) {
    if(!nleft) {
        int h=accumulate(profile.begin(),profile.end(),0);
        int l=count(profile.begin(),profile.end(),1);
        int b=count_if(profile.begin(),profile.end(),[](int r){return r>=3;});
        int z=max({h,2*l-b,2*h-f*(f-1)/2+max(0,l*(l-1)/2-b)});
        if(z+f>n)return;
        for(int a:profile)cerr<<a;
        cerr<<" start"<<endl;
        Build{f};
        stats.print();
        assert(stats.open==0);
        return;
    }
    for(int r=1;r<=maxval;r++){
        profile.push_back(r);
        classes(f,nleft-1,r);
        profile.pop_back();
    }
}
int main(int argc,char**argv){
    assert(argc==1 || argc==3);
    int a=argc>1?stoi(argv[1]):4;
    int b=argc>2?stoi(argv[2]):9;
    assert(3<=a && a<=b && b<=9);
    for(int f=a;f<=b;f++)classes(f,f,5);
}
