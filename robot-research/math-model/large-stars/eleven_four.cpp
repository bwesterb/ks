// 057zzae. At most three forced ones on 25 real rays with eleven bases.
// First generate marked incidence graphs. Then block the bad selections.
#include <ctime>
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
#include "real_path_signs.hpp"
#include "four_loose.hpp"
int n,T,f;
struct Count{
 uint64_t shapes=0,eligible=0,marks=0,distinct=0,starts=0,nodes=0,raw=0,angles=0,open=0;
 void print(size_t seen){
  cerr<<"seconds "<<double(clock())/CLOCKS_PER_SEC<<" seen "<<seen<<" shapes "<<shapes<<" eligible "<<eligible<<" marks "<<marks<<" distinct "<<distinct<<" starts "<<starts<<" nodes "<<nodes<<" raw "<<raw<<" angles "<<angles<<" open "<<open<<endl;
 }
} stats;
struct Generate11{
    set<Graph> seen,marked;

    void choose(const Graph& g, Mask a,Mask f,int r){
        if(!r){
            ++stats.marks;
            Graph h=g;
            for(Mask q=f;q;q&=q-1){int i=first(q);h[i]|=bit(i);}
            if(!marked.insert(key(h,n)).second)return;
            ++stats.distinct;
            cout<<f;
            for(int i=0;i<n;i++)cout<<" "<<g[i];
            cout<<"\n";
            return;
        }
        for(;a;a&=a-1){
            if(size_of(a)<r)return;
            int i=first(a);
            choose(g,(a&(a-1))&~g[i],f|bit(i),r-1);
        }
    }
    void emit(const Graph& g) {
        stats.shapes++;
        Mask Q=bit(n)-1,shared=0,bad=0;
        for(int i=0;i<n;i++)if(size_of(g[i])>=4)shared|=bit(i);
        for(int i=0;i<n;i++)if(shared&bit(i)){
            if(size_of(g[i])>4 && T==11)bad|=bit(i);
            if(size_of(g[i])==2*(T-9)){
                if(size_of(g[i]&shared)<24+2*(T-9)-n)bad|=bit(i);
                int k=0;
                for(Mask y=g[i];y;y&=y-1){
                    int r=size_of(g[first(y)])/2;
                    if(r>3)bad|=bit(i);
                    k+=r-1;
                }
                if(k>6)bad|=bit(i);
            }
            if(size_of(g[i])>n-19)bad|=bit(i);

        }
        Q&=~neighbours(g,bad);
        // Keep only one private slot from each basis.
        for(int i=0;i<n;i++)if(!(shared&bit(i)))Q&=~(g[i]&~shared&~(bit(i)-1));
        if(size_of(Q)<f)return;
        ++stats.eligible;
        choose(g,Q,0,f);
    }
    void materialize(const Graph& q){
        Graph g{};
        Mask bases[16]{};
        int m=0;
        for(int i=0;i<T;i++)for(Mask a=q[i]&(bit(i)-1);a;a&=a-1){
            int j=first(a);
            Mask common=q[i]&q[j];
            if(common && first(common)<i)continue;
            for(Mask z=common|bit(i)|bit(j);z;z&=z-1)bases[first(z)]|=bit(m);
            m++;
        }
        for(int i=0;i<T;i++){
            Mask t=bases[i];
            if(size_of(t)>3)return;
            while(size_of(t)<3)t|=bit(m++);
            for(Mask a=t;a;a&=a-1)g[first(a)]|=t^bit(first(a));
        }
        assert(m==n);
        if(Search::strict(g,n))emit(g);
    }
    // Add cliques of the basis intersection graph in order of size.
    void visit(const Graph& q,int k,int r) {
        if(!seen.insert(key(q,T)).second)return;
        if(!k){materialize(q);return;}
        Mask available=0,far[16]{};
        for(int i=0;i<T;i++){
            Mask w=bit(i);
            for(int j=0;j<3;j++)w|=neighbours(q,w);
            far[i]=(bit(T)-bit(i))&~w;
            available|=bit(i);
        }
        for(int l=2;l<=min(r,k+1);l++){
            auto rec=[&](auto&& self,int nleft,Mask z,Mask c)->void{
                if(!nleft){
                    Graph h=q;
                    for(Mask a=c;a;a&=a-1)h[first(a)]|=c^bit(first(a));
                    visit(h,k+1-l,l);
                    return;
                }
                for(;z;z&=z-1){
                    if(size_of(z)<nleft)return;
                    int i=first(z);
                    self(self,nleft-1,z&far[i],c|bit(i));
                }
            };
            rec(rec,l,available,0);
        }
    }
};
struct Solver {
    Mask N=bit(n)-1;
    Mask F,Z,loose=0,priv=0,many=0; int mult[25]{},min_deg[25]{};
    vector<Mask> triples,rows;
    vector<pair<int,int>> twins;
    Mask base[25]{},occ[25]{},single[25]{};

    Solver(const Graph& g,Mask f0):F(f0),Z(neighbours(g,F)) {
        ++stats.starts;
        for(int i=0;i<n;i++) {
            base[i]=g[i];
            mult[i]=size_of(g[i])/2;
            if(mult[i]==1)priv|=bit(i);
            min_deg[i]=(bit(i)==F?2:3);
            for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask k=g[i]&g[j]&(bit(j)-1);
                if(k)triples.push_back(bit(i)|bit(j)|k);
            }
        }
        assert(int(triples.size())==T);
        for(unsigned k=0;k<triples.size();k++){
            Mask t=triples[k];
            if(!(t&~priv))loose|=t;
            for(Mask a=t;a;a&=a-1){
                int j=first(a);
                occ[j]|=bit(k);
                single[j]=size_of(t&priv);
            }
        }

        generate(g);
    }
    set<Graph> seen;
    // First fix the retained contacts between loose bases.
    void generate(const Graph& g){
        Graph h=g;
        for(Mask a=F;a;a&=a-1)h[first(a)]|=bit(first(a));
        if(!seen.insert(key(h,n)).second)return;
        Graph ban{};
        for(Mask a=loose;a;a&=a-1)ban[first(a)]=loose;
        twins.clear();
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)
            if(bool(F&bit(i))==bool(F&bit(j)) && !((g[i]^g[j])&~(bit(i)|bit(j))))twins.emplace_back(i,j);
        vector<Mask> good;
        colour(g,F,neighbours(g,F),good);
        if(good.empty())return;
        rows.clear();colour(g,0,0,rows);
        visit(g,rows,good,ban);

        for(Mask a=loose;a;a&=a-1) {
            int i=first(a);
            Mask far=bit(i);
            for(int d=0;d<3;d++)far|=neighbours(g,far);
            for(Mask b=(a&(a-1))&~far;b;b&=b-1){
                int j=first(b);
                if((bit(i)&F)&&(bit(j)&F))continue;
                h=g;link(h,i,j);generate(h);
            }
        }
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

    void visit(const Graph& g,const vector<Mask>& bad,const vector<Mask>& good, Graph ban){
        ++stats.nodes;
        if(stats.nodes%100000000==0)stats.print(0);
        // Every final colouring comes from the current good list.
        Mask FM=N,ever=0;
        for(Mask s:good){FM&=s;ever|=s;}
        Mask never=N^ever;
        Mask possible=0;
        Graph edge{};
        Mask check=0;
        // Endpoints of non-backtracking two-step walks are distinct.
        int room[25]{};
        Mask saturated=0;
        Mask tight[9]{};
        for(int i=0;i<n;i++){
            int d=size_of(g[i]);
            room[i]=n-1-size_of(g[i]&~base[i]);
            for(Mask a=g[i];a;a&=a-1)room[i]-=max(3,size_of(g[first(a)]))-1;
            if(room[i]<(d<3?3:0))return;
            if(!room[i])saturated|=bit(i);
            tight[min(8,max(3,d+1))]|=bit(i);
        }
        for(int j=7;j>=3;j--)tight[j]|=tight[j+1];

        for(int i=0;i<n;i++){
            int d=size_of(g[i]);
            if(d+1<min_deg[i])return;
            if(never&bit(i)) {
                if(((FM&g[i])&&d>n-19) || mult[i]>T-9)return;
                if(mult[i]==T-9){
                    int k=0;
                    check|=bit(i);
                    if(size_of(base[i]&~priv)<24+size_of(base[i])-n)return;
                    for(Mask a=g[i];a;a&=a-1){
                        int j=first(a),r=mult[j]-int((base[i]>>j)&1);
                        if(r>2)return;
                        k+=r;
                    }
                    if(k>6)return;
                }
                if(d==n-19 && (FM&g[i]))continue;
            }
            if(room[i]<3 || (d>=3 && (g[i]&saturated)))continue;
            Mask q=neighbours(g,g[i]);
            edge[i]=N&~(bit(i)|g[i]|q|neighbours(g,q)|ban[i]);
            if(room[i]<8)edge[i]&=~tight[room[i]+1];
            if(FM&bit(i)){
                edge[i]&=~FM;
                for(Mask a=edge[i];a;a&=a-1)if(size_of(g[first(a)])>=n-19)edge[i]&=~bit(first(a));
            }
            if(d>=n-19)edge[i]&=~FM;
            possible|=bit(i);
        }
        Graph together{};
        for(Mask s:bad)for(Mask a=s;a;a&=a-1)together[first(a)]|=s;
        for(int i=0;i<n;i++)edge[i]&=possible&together[i];
        for(int i=0;i<n;i++)for(Mask z=edge[i];z;z&=z-1){
            int j=first(z);
            if(!(edge[j]&bit(i)))edge[i]&=~bit(j);
        }
        for(auto[i,j]:twins){
            Mask q=((g[i]^g[j])|edge[i]|edge[j])&~(bit(i)|bit(j));
            Mask b=q&-q;
            if((g[j]&b)&&!(b&(g[i]|edge[i])))return;
        }
        int pivot=-1,low=999;
        Mask partners=0,row=0;

        Graph one{};
        Mask D4=0;
        Mask forcezero=never;
        for(Mask a=priv;a;a&=a-1) {
            int i=first(a);
            Mask x=g[i]&~base[i], pool=x|edge[i];
            if(!x && !edge[i])return;
            if(size_of(x)>1)continue;
            Mask zero=forcezero;
            zero&=~bit(i);
            Mask forbid=FM|neighbours(g,zero&~priv);
            if(single[i]>=n-23)forbid|=neighbours(g,zero);
            else for(Mask q=zero&priv;q;q&=q-1)if(single[first(q)]>=n-23)forbid|=g[first(q)];
            if(loose&bit(i))forbid|=Z&priv;
            if(loose&bit(i)&Z)forbid=N;
            one[i]=pool&~forbid;
            if(!(x?x&one[i]:one[i]))D4|=bit(i);
        }
        // Every arrow x→y with a private target prevents a second cubic source in
        // a basis at y when enough private vertices are lost.
        Mask must3=0;
        for(Mask a=priv;a;a&=a-1){
            int i=first(a);
            Mask c=(g[i]|edge[i])&~base[i];
            if(size_of(c)<2)must3|=bit(i);
        }
        for(Mask a=priv&~D4;a;a&=a-1) {
            int i=first(a);
            Mask x=g[i]&~base[i];
            if(size_of(x)>1)continue;
            if(x)one[i]&=x;
            for(Mask b=one[i];b;b&=b-1){
                int j=first(b);
                Mask m=(priv&bit(j))?(base[j]&must3):0;
                for(;m;m&=m-1)if(int(single[i]+single[first(m)])>=n-22){
                    one[i]&=~bit(j);break;
                }
            }
            if(!one[i])D4|=bit(i);
        }
        // If a cubic arrow is forced, its private target cannot have
        // any private cubic mate eligible for the same deletion.
        for(Mask a=must3;a;a&=a-1){
            int i=first(a);
            if(!one[i])return;
            int j=first(one[i]);
            for(Mask m=(priv&bit(j))?(base[j]&priv):0;m;m&=m-1)
                if(int(single[i]+single[first(m)])>=n-22)D4|=bit(first(m));
        }
        if(D4&must3)return;
        for(int i=0;i<n;i++) {
            int d=size_of(g[i]);
            int need=3+int((D4>>i)&1)-d;
            if(need<=0)continue;
            Mask c=edge[i];
            if(size_of(c)<need)return;
            if(size_of(c)==need)c&=-c;
            if(size_of(c)<low){
                low=size_of(c);
                pivot=i;
                partners=c;
            }
        }

        if(!Search::strict(g,n))return;
        // A geometric colouring must still have at least six rays.
        // Some wing at each marked centre has both mates blocked.
        Mask real=0,wings=0;
        for(Mask s:good)if(size_of(s)>=6){
            Mask all=0;
            for(Mask p=FM;p;p&=p-1){
                int j=first(p);
                Mask sol=0;
                for(Mask t=occ[j];t;t&=t-1){
                    Mask w=triples[first(t)]^bit(j);
                    int a=first(w),b=first(w&(w-1));
                    if(((g[a]|edge[a])&s&~bit(j)) && ((g[b]|edge[b])&s&~bit(j)))sol|=(t&-t);
                }
                if(!sol){all=0;break;}
                all|=sol;
            }
            if(all){real|=s;wings|=all;}
        }
        if(!real)return;
        for(Mask p=FM;p;p&=p-1){
            int j=first(p);
            Mask t=occ[j]&wings;
            if(size_of(t)!=1)continue;
            for(Mask w=triples[first(t)]^bit(j);w;w&=w-1){
                int i=first(w);
                if(g[i]&real&~bit(j))continue;
                Mask c=edge[i]&real;
                if(!c)return;
                if(size_of(c)<low){
                    low=size_of(c);pivot=i;partners=c;
                }
            }
        }
        // Restore a missed basis by a switch at x.
        for(int i=0;i<n;i++) {
            for(Mask w=occ[i];w;w&=w-1) {
                Mask t=triples[first(w)];
                Mask old=g[i]&~(t|(base[i]&priv));
                if(t&priv)for(Mask p=FM&~bit(i);p;p&=p-1) {
                    int j=first(p);
                    if(old&~bit(j))continue;
                    Mask c=0;
                    for(Mask s:bad)if((s&bit(i))&&!(s&bit(j)))c|=s;
                    c&=edge[i];
                    if(!c)return;
                    if(size_of(c)<low){
                        low=size_of(c);pivot=i;partners=c;
                    }
                }
                // Omit this basis while selecting some neighbour j of F.
                for(Mask q=(check|((t&priv)?(never&priv):0))&~(g[i]|bit(i));q;q&=q-1){
                    int j=first(q);
                    if(!(check&bit(j)) && (T>11||size_of(t&priv)+int(single[j])<n-22))continue;
                    if(old&~g[j])continue;
                    Mask c=0;
                    for(Mask s:bad)if((s&bit(i))&&(s&bit(j)))c|=s;
                    c&=edge[i];
                    if(!c)return;
                    if(size_of(c)<low){low=size_of(c);pivot=i;partners=c;}
                }
            }
        }
        // At most two of the pair contexts at j admit an endpoint
        // with fewer than two active blockers.
        for(Mask q=check;q;q&=q-1){
            int j=first(q),lost=0;
            for(Mask t:triples)if(!(bit(j)&t)&&(g[j]&t)){
                for(Mask a=t&~g[j];a;a&=a-1){
                    int i=first(a);
                    Mask blockers=(g[i]|edge[i])&~(t|g[j]|bit(j)|(base[i]&priv));
                    if(size_of(blockers)<2){if(++lost>2)return;break;}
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
            cout<<n<<" "<<T<<" "<<F;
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
                if(!b.empty()){
                    a.reserve(bad.size());
                    for(Mask s:bad)if((s&e)!=e)a.push_back(s);
                    visit(h,a,b,ban);
                }
                link(ban,i,j);
            }
        }
    }
};

}
int main(int argc,char**argv){
    assert(argc==4);
    n=stoi(argv[1]);
    T=stoi(argv[2]);
    f=stoi(argv[3]); assert(n==25 && T==11);
    assert(f==0 || f==4);
    if(f>0){
        Generate11 z;
        z.visit(Graph{},3*T-n,3*T-n+1);
        stats.print(z.seen.size());
    }else{
        Mask q;
        while(cin>>q){
            Graph g{};
            for(int i=0;i<n;i++)if(!(cin>>g[i]))abort();
            assert(size_of(q)==4);
            Mask priv=0;
            for(int i=0;i<n;i++)if(size_of(g[i])==2)priv|=bit(i);
            int k=0;
            for(Mask a=priv;a;a&=a-1)if(!(g[first(a)]&~priv))k++;
            if(k>=12){
               assert(k==12);
               loose::Joint z(g,q);
               z.run();
               loose::st.log();
            }else{
               Solver z(g,q);
               stats.print(0);
            }
        }
        assert(cin.eof());
        stats.print(0);
        assert(stats.open==0 && loose::st.open==0);
    }
}
