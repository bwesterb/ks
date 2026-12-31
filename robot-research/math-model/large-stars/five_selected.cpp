// 057zzx. Read the output of five_selected.py.
// Rays 0 to 4 are the five selected ones, including those marked by F.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
int countRows=0,raw=0,strict=0,pending=0;
long nodes=0;
constexpr int n=25;
constexpr Mask P=31,N=bit(n)-1,U=N^P;
struct Job{
    Mask F,companions=0,loose=0,priv=0;
    Graph base;
    vector<Mask> sets,rows;
    vector<pair<int,int>> twins;
    vector<pair<int,int>> wings[5];
    void colour(const Graph& g,Mask y,Mask x){
        Mask q=0;
        for(Mask t:sets)if(!(t&y)) {
            Mask a=t&~x;
            if(!a)return;
            if(!q||size_of(a)<size_of(q))q=a;
        }
        if(!q){
            if((y&F)!=F)rows.push_back(y);
            return;
        }
        for(Mask p=q;p;p&=p-1){
            int i=first(p);
            colour(g,y|bit(i),x|g[i]);
        }
    }
    void visit(const Graph& g,const vector<Mask>& bad,Graph ban){
        nodes++;
        Graph edge{};
        Mask possible=0;
        for(int i=0;i<n;i++){
            int d=size_of(g[i]);
            if((g[i]&F) && d==6)continue;
            int room=n-1;
            for(Mask q=g[i];q;q&=q-1){
                int j=first(q);
                room-=max(2+(j>=5),size_of(g[j]))-1;
            }
            if(room<0)return;
            if(!room)continue;
            Mask q=neighbours(g,g[i]);
            edge[i]=N&~(bit(i)|g[i]|q|neighbours(g,q)|ban[i]);
            if(i<5)edge[i]&=U;
            if(room==1)edge[i]&=P;
            if(d>=6)edge[i]&=~F;
            if(F&bit(i))for(Mask a=edge[i];a;a&=a-1)
                if(size_of(g[first(a)])>=6)edge[i]&=~bit(first(a));
            possible|=bit(i);
        }
        // Every further edge must still have a private witness.
        Graph together{};
        for(Mask s:bad)for(Mask a=s;a;a&=a-1)together[first(a)]|=s;
        for(int i=0;i<n;i++)edge[i]&=possible&together[i];
        for(auto[i,j]:twins){
            Mask q=((g[i]^g[j])|edge[i]|edge[j])&~(bit(i)|bit(j));
            Mask b=q&-q;
            if((g[j]&b)&&!(b&(g[i]|edge[i])))return;
        }
        int low=999,pivot=-1;Mask row=0,partners=0;
        auto ask=[&](int i,Mask c) {
            if(size_of(c)<low){low=size_of(c);pivot=i;partners=c;}
            return bool(c);
        };
        // Each forced member of the chosen row has at least one
        // basis where both mates are blocked by other selected rays.
        for(Mask a=F;a;a&=a-1){
            int u=first(a),num=0;
            Mask other=P&~bit(u);
            int i=-1,j=-1;
            for(auto[x,y]:wings[u]){
                if(!((g[x]|edge[x])&other)||!((g[y]|edge[y])&other))continue;
                num++;i=x;j=y;
            }
            if(!num)return;
            if(num==1)for(int w:{i,j})if(!(g[w]&other)&&!ask(w,edge[w]&other))return;
        }
        Mask blocked=0;
        for(Mask a=priv&U;a;a&=a-1)if(base[first(a)]&F)blocked|=bit(first(a));
        // Only the 20 omitted rays necessarily have degree three.
        for(Mask a=priv&U;a;a&=a-1){
            int i=first(a);
            Mask x=g[i]&~base[i];
            if(!x && !ask(i,edge[i]))return;
            if((loose&bit(i))&&size_of(x)==1&&(x&blocked)&&!ask(i,edge[i]))return;
            if(!(companions&bit(i))&&sets.size()!=11)continue;
            for(Mask p=F;p;p&=p-1) {
                int j=first(p);
                if(x&~bit(j))continue;
                Mask c=0;
                for(Mask s:bad)if((s&bit(i))&&!(s&bit(j)))c|=s;
                if(!ask(i,c&edge[i]))return;
            }
        }
        for(Mask s:bad){
            int d=0;
            for(Mask a=s;a&&d<low;a&=a-1)d+=size_of(edge[first(a)]&a);
            if(!d)return;
            if(d<low){low=d;pivot=-1;row=s;}
        }
        if(low==999){
            ++raw;
            if(!Search::strict(g,n))return;
            ++strict;
            {
                cosine::Test test;
                for(int d:{1,8,34})if(test.refuted(n,g.data(),d))return;
            }
            ++pending;
            if(pending<=10){
                cout<<countRows;
                for(int i=0;i<n;i++)cout<<" "<<g[i];
                cout<<endl;
            }
            return;
        }
        for(Mask p=pivot<0?row:bit(pivot);p;p&=p-1){
            int i=first(p);
            for(Mask q=edge[i]&(pivot<0?p:partners);q;q&=q-1){
                int j=first(q);
                Graph h=g;
                link(h,i,j);
                Mask e=bit(i)|bit(j);
                vector<Mask>a;
                for(Mask s:bad)if((s&e)!=e)a.push_back(s);
                visit(h,a,ban);
                link(ban,i,j);
            }
        }
    }
    Job(const Graph& g,Mask f):F(f),base(g){
        countRows++;
        if(!Search::strict(g,n))return;
        for(int i=0;i<n;i++)if(size_of(g[i])==2)priv|=bit(i);
        for(int i=0;i<5;i++)for(Mask a=g[i];a;a&=a-1) {
            int x=first(a);
            Mask y=g[i]&g[x];
            if(y<bit(x)){
                Mask t=bit(i)|bit(x)|y;
                wings[i].emplace_back(x,first(y));
                sets.push_back(t);
                if(size_of(t&priv)>=2)companions|=t&priv;
                if((t&priv)==t)loose|=t;
            }
        }
        for(int i=5;i<n;i++)for(int j=5;j<i;j++)
            if(!((g[i]^g[j])&~(bit(i)|bit(j))))twins.emplace_back(i,j);
        colour(g,0,0);
        visit(g,rows,Graph{});
    }
};
}
int main(){
    Graph g{};int f,last=0;
    while(cin>>f){
        for(int i=0;i<n;i++)if(!(cin>>g[i]))return 2;
        assert((f&~31)==0 && size_of(f)==4);
        int t=0;
        for(int i=0;i<5;i++)t+=size_of(g[i]);
        assert(!(t%2));
        t/=2;
        if(t!=last){
            if(last)cerr<<last<<" patterns "<<countRows<<" nodes "<<nodes<<" raw "<<raw
                        <<" intervals "<<strict<<" left "<<pending<<endl;
            last=t;
        }
        Job(g,f);
    }
    assert(cin.eof() && countRows);
    cerr<<last<<" patterns "<<countRows<<" nodes "<<nodes<<" raw "<<raw
        <<" intervals "<<strict<<" left "<<pending<<endl;
    assert(!pending);
}
