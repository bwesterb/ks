// 057zzn and 057zzs. At least three forced ones of multiplicity two or three,
// on 24 rays with every mate of every forced one of degree at most four.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
constexpr int n=24;
struct Summary{
    uint64_t shapes=0,live=0,nodes=0,raw=0,open=0;
    void print() {
        cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<" shapes "<<shapes<<" live "<<live<<" nodes "<<nodes<<" raw "<<raw<<" open "<<open<<endl;
    }
} stats;

struct Solver {
    static constexpr Mask N=bit(n)-1;
    Mask F,Z;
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
        // First list every good colouring. At most twelve residual rays.
        vector<Mask> good;
        colour(g,F,Z,good);
        if(!feasible(good))return;
        ++stats.live;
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
        // Each separate prescription j=0 must fail. In that test,
        // discard all extra edges at j and use degree at least three.
        for(int i=f;i<n;i++){
            int d=size_of(g[i]);
            if(d>3)continue;
            if(d==3 && !((g[i]&F)&~base[i]))continue;
            for(int j=0;j<f;j++)if(d<3 || ((g[i]&~base[i])&bit(j))){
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
            if(f==3){
                cosine::Test test;
                for(int d:{1,8,34})if(test.refuted(n,g.data(),d))return;
            }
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
struct Build{
    int f,b; Mask F,N;
    set<Graph> seen,canonical;
    int start=0,passed=0,emitted=0;
    Build(int f,int b):f(f),b(b),F(bit(f)-1),N(bit(n)-1){
        grow(Graph{},0,0,f);
        print();
    }
    void print(){
        cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<" f "<<f<<" b "<<b<<" seen "<<seen.size()<<" stars "<<start<<" directed "<<passed<<" canonical "<<canonical.size()<<" covered "<<emitted<<endl;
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
    // The remaining triples use at least two rays beyond the stars.
    void fill(const Graph& g,int m,int k,int t,Mask privatez){
        Graph h=g;
        for(int i=0;i<f;i++)h[i]|=bit(i);
        if(!canonical.insert(key(h,k)).second)return;
        if(!Search::strict(g,k))return;
        if(k==n && t+2*f+b>=11){
            emitted++;
            Solver(g,m,f);
        }
        Mask available=may_share(g,privatez)|(N&~(bit(m)-1));
        Mask far[n]{};
        for(Mask s=available;s;s&=s-1){
            int i=first(s);
            Mask z=bit(i);
            for(int d=0;d<3;d++)z|=neighbours(g,z);
            far[i]=s&~z;
            if(privatez&bit(i))far[i]&=~privatez;
        }
        for(Mask s=available&(bit(k+1)-1);s;s&=s-1){
            int i=first(s),l=max(k,i+1);
            for(Mask a=far[i]&(bit(l+1)-1);a;a&=a-1){
                int j=first(a),r=max(l,j+1);
                for(Mask b=far[i]&far[j]&(bit(r+1)-1);b;b&=b-1){
                    int y=first(b);
                    h=g;
                    link(h,i,j);link(h,i,y);link(h,j,y);
                    fill(h,m,max(r,y+1),t+1,privatez&~bit(i));
                }
            }
        }
    }

    // The threefold case of 051k allows at most one shared mate per wing.
    Mask may_share(const Graph& g,Mask privatez){
        for(int i=0;i<b;i++)
            for(Mask a=g[i];a;a&=a-1) {
                int x=first(a);
                if(size_of(g[x])>2)privatez&=~(g[i]&g[x]);
            }
        return privatez;
    }
    // Build the stars, starting with the threefold rays. A loop in
    // the relabelling key records membership in F.
    void grow(const Graph& g,int i,int p,int m){
        Graph h=g;
        for(int j=0;j<f;j++)h[j]|=bit(j);
        if(!seen.insert(key(h,m)).second)return;
        if(i==f) {
            start++;
            if(!Search::strict(g,m))return;
            Mask privatez=0;
            vector<Mask> t;
            for(int j=f;j<m;j++)if(size_of(g[j])==2)privatez|=bit(j);
            for(int j=0;j<f;j++)for(Mask a=g[j];a;a&=a-1){
                int x=first(a);
                Mask y=g[j]&g[x];
                if(y<bit(x))t.push_back(bit(j)|bit(x)|y);
            }
            assert(int(t.size())==2*f+b);
            if(free_switch(g,t,0,privatez))return;
            passed++;
            fill(g,m,m,0,privatez);
            return;
        }
        Mask candidates=0;
        for(int x=f;x<m;x++)if(size_of(g[x])==2)candidates|=bit(x);
        candidates=may_share(g,candidates);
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
                if(i<b && y<m)continue;
                h=g;
                link(h,i,x);link(h,i,y);link(h,x,y);
                bool done=(p+1==(i<b?3:2));
                grow(h,i+done,done?0:p+1,max(m,y+1));
            }
        }
    }
};
}
int main(int argc,char**argv){
    assert(argc==1 || argc==3);
    int a=argc>1?stoi(argv[1]):4;
    int b=argc>2?stoi(argv[2]):8;
    assert(3<=a && a<=b && b<=8);
    for(int i=a;i<=b;i++) for(int j=0;j<=i&&6*i+5*j<=48;j++){
        Build{i,j};
        stats.print();
        assert(stats.open==0);
    }
}
