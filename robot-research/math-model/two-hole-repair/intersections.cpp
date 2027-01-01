// 107h. Generate the binary graphs, then complete each on N rays.
// C++20 with assertions enabled.
#include <cstdint>
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <iostream>
#include <vector>
#include <string>
#include <map>
#include <set>
using namespace std;

using Mask=uint32_t;
using Count=long long;
constexpr Mask bit(int i){return Mask(1)<<i;}
#define each(i,M) for(Mask _##i=(M);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)

int T,N;
bool one_double;

struct Graph{
    int n=0;
    Mask v[32]{};
    void set(int i,int j){v[i]|=bit(j);v[j]|=bit(i);}
    void drop(int i,int j){v[i]^=bit(j);v[j]^=bit(i);}
    bool edge(int i,int j)const{return v[i]&bit(j);}
    bool square()const{
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)
            if(popcount(v[i]&v[j])>1)return true;
        return false;
    }
    bool bip(int h)const{
        Mask left=(bit(n)-1)^bit(h),S[2]{};
        while(left){
            Mask f=bit(countr_zero(left));
            S[0]|=f;
            left^=f;
            for(int j=0;f;j^=1){
                Mask g=0;
                each(i,f)g|=v[i];
                if(g&S[j])return false;
                f=g&left;
                left^=f;
                S[j^1]|=f;
            }
        }
        return true;
    }
    // Path sign test of 057zzaj, retaining all signs as variables.
    bool parity()const{
        int var[30][30]{},w=0;
        struct Row{int a,b,sign;};
        Row dots[30][30]{};
        constexpr int count=436;
        array<uint64_t,7> rank[count];
        bool known[count]{};
        for(int x=0;x<n;++x)each(i,v[x])each(j,v[x]&(bit(i)-1)){
            assert(!var[i][j]);
            var[i][j]=var[j][i]=++w;
        }
        for(int x=0;x<n;++x)each(y,v[x]&(bit(x)-1))
        each(i,v[x]&~bit(y))each(j,v[y]&~bit(x)){
            int a=var[i][y],b=var[x][j],u=(i>y)^(x>j);
            assert(a&&b);
            auto [c,d,f]=dots[i][j];
            if(i!=j&&!c){dots[i][j]=dots[j][i]={a,b,u};continue;}
            array<uint64_t,7> r{};
            r[0]=f^u;
            for(int e:{a,b,c,d})if(e)r[e/64]^=uint64_t(1)<<(e%64);
            for(int z=w/64;z>=0;--z)while(r[z]){
                int h=z*64+63-countl_zero(r[z]);
                if(!h)return false;
                if(!known[h]){rank[h]=r;known[h]=true;z=-1;break;}
                for(int k=0;k<=z;++k)r[k]^=rank[h][k];
            }
        }
        return true;
    }
};

struct Basis{
    Mask at[32]{},row[16]{};
    int t=0;
    void add(Mask e){
        assert(t<16);
        row[t]=e;
        each(i,e)at[i]|=bit(t);
        ++t;
    }
    void pop(){
        --t;
        each(i,row[t])at[i]^=bit(t);
    }
    bool colour(const Graph&g,Mask stay,Mask possible)const{
        if(!stay)return true;
        Mask pick=~Mask(0);
        each(j,stay){
            Mask x=row[j]&possible;
            if(!x)return false;
            if(popcount(x)<popcount(pick)){pick=x;if(popcount(pick)==1)break;}
        }
        each(i,pick)if(colour(g,stay&~at[i],possible&~g.v[i]))return true;
        return false;
    }
};

struct Form{
    Graph g;
    Basis e;
    int l=4;
    vector<array<int,6>> hex;
    static map<array<int,2>,array<Count,4>> stats;
    static set<string> known;

    void ring(int s,int d,int n,int r){
        int id[8];
        for(int i=0;i<n;++i)id[i]=!i?s:(i==r?d:g.n++);
        for(int i=0;i<n;++i)g.set(id[i],id[(i+1)%n]);
        if(n==6)hex.push_back({id[0],id[1],id[2],id[3],id[4],id[5]});
    }

    // Equitable partitions, individualize any remaining non-singleton.
    string key(vector<Mask> col){
        while(int(col.size())<g.n){
            vector<Mask> next;
            for(Mask a:col){
                if(popcount(a)==1){next.push_back(a);continue;}
                map<vector<int>,Mask> split;
                each(i,a){
                    Mask mate=0;
                    each(j,e.at[i])mate|=e.row[j]^bit(i);
                    vector<int> sig;
                    for(Mask b:col)sig.push_back(4*popcount(g.v[i]&b)+popcount(mate&b));
                    split[sig]|=bit(i);
                }
                for(auto &[s,w]:split)next.push_back(w);
            }
            if(next.size()==col.size()){
                int k=0;
                while(popcount(col[k])==1)++k;
                string best;
                each(i,col[k]){
                    auto alt=col;
                    alt[k]^=bit(i);
                    alt.insert(alt.begin()+k,bit(i));
                    string w=key(alt);
                    if(best.empty()||w<best)best=w;
                }
                return best;
            }
            col=move(next);
        }
        string w;
        if(one_double)for(Mask v:col)w+=char('0'+bool(v&e.row[0]));
        for(int i=0;i<g.n;++i)for(int j=0;j<i;++j){
            int x=countr_zero(col[i]),y=countr_zero(col[j]);
            w+=char('0'+g.edge(x,y)+bool(e.at[x]&e.at[y]));
        }
        return w;
    }
    void retain(){
        ++stats[{l,g.n}][2];
        if(!known.insert(key({bit(l)-1,bit(g.n)-bit(l)})).second)return;
        ++stats[{l,g.n}][3];
        cout<<l<<" "<<g.n;
        for(int i=0;i<g.n;++i)cout<<" "<<g.v[i];
        for(int j=0;j<e.t;++j)cout<<" "<<e.row[j];
        cout<<"\n";
    }

    // Choose the required pairs. spare counts incidences beyond the required lower bounds.
    void pairs(int i,int spare){
        if(e.t>T||spare<0)return;
        if(i==g.n){
            if(e.t!=T||e.colour(g,bit(T)-1,bit(g.n)-1))return;
            retain();
            return;
        }
        Mask free=g.v[i]&~(bit(i+1)-1);
        each(j,free)if(popcount(e.at[j])==(one_double?2:4))free^=bit(j);
        int need=(i<l?2:1)-popcount(e.at[i]);
        for(Mask add=free;;add=(add-1)&free){
            int extra=popcount(add)-need;
            if(extra>=0&&extra<=spare&&e.t+popcount(add)<=T
               &&(!one_double||extra<=(i>=l))){
                each(j,add)e.add(bit(i)|bit(j));
                pairs(i+1,spare-extra);
                for(Mask a=add;a;a&=a-1)e.pop();
            }
            if(!add)break;
        }
    }
    void generate(){
        ++stats[{l,g.n}][0];
        for(int i=0;i<l;++i)if(!g.bip(i))return;
        assert(!g.square());
        for(int i=l;i<g.n;++i)if(g.bip(i))return;
        ++stats[{l,g.n}][1];
        if(!one_double){pairs(0,2*T-g.n-l);return;}
        for(int i=0;i<g.n;++i){
            e.add(bit(i));
            pairs(0,2*T-1-g.n-l);
            e.pop();
        }
    }
    // Up to two further vertices. Each can meet the cycles at most once.
    void extra_vertices(){
        if(2*T-one_double-l-g.n<0)return;
        generate();
        if(2*T-one_double-l-g.n==0)return;
        int p=g.n++;
        if(one_double)generate(); // A singleton can have no neighbour in K.
        for(int i=0;i<p;++i){g.set(i,p);generate();g.drop(i,p);}
        if(2*T-one_double-l-g.n>0){
            int q=g.n++;
            g.set(p,q);
            generate();
            for(int i=0;i<p;++i){g.set(i,p);generate();g.drop(i,p);}
            for(auto &c:hex)for(int i=0;i<3;++i){
                int a=c[i],b=c[i+3];
                g.set(a,p);g.set(b,q);
                generate();
                g.drop(a,p);g.drop(b,q);
            }
            g.drop(p,q);
            for(int i=0;i<p;++i)for(int j=0;j<=i;++j){
                g.set(i,p);g.set(j,q);
                generate();
                g.drop(i,p);g.drop(j,q);
            }
            --g.n;
        }
        --g.n;
    }
};
map<array<int,2>,array<Count,4>> Form::stats;
set<string> Form::known;

void forms(){
    for(int l=4;l<=5;++l)for(int oct=-1;oct<(l==4?4:0);++oct)
    for(int i=1;i<=4;++i)for(int j=1;j<=4;++j)
    for(int a=1;a<=4;++a)for(int b=1;b<=4;++b){
        if(!((i+j+a+b+l-4)&1))continue;
        array<int,4> d{i,j,a,b};
        bool valid=true;
        for(int u=0;u<4;++u)if(d[u]==4&&u!=oct)valid=false;
        if(!valid)continue;
        Form f;
        f.l=f.g.n=l;
        if(l==5)f.g.set(0,4);
        for(int u=0;u<4;++u)f.ring(u,(u+1)%l,u==oct?8:6,d[u]);
        f.extra_vertices();
    }
    for(auto [k,t]:Form::stats)
        cerr<<k[0]<<" "<<k[1]<<" "<<t[0]<<" "<<t[1]<<" "<<t[2]<<" "<<t[3]<<"\n";
}

struct Complete{
    Graph g;
    int l=0,n=0;
    Basis e,b;
    Mask allowed[16]{},near[32]{},have[32]{};
    array<Count,5> stats{};
    bool read(){
        if(!(cin>>l>>n))return false;
        g.n=N;
        for(int i=0;i<n;++i)cin>>g.v[i];
        for(int i=0;i<T;++i){Mask x;cin>>x;e.add(x);}
        assert(cin);
        return true;
    }
    void attach(){
        fill(allowed,allowed+16,0);
        for(int i=0;i<n+one_double;++i){
            Mask f=bit(i)|g.v[i];
            each(j,g.v[i])f|=g.v[j];
            near[i]=f;
        }
        // Two pairs sharing a centre must be at distance at least three.
        for(int i=0;i<e.t;++i){
            Mask f=0;
            each(j,e.row[i])f|=near[j];
            for(int j=i+1;j<e.t;++j)if(!(f&e.row[j]))allowed[i]|=bit(j);
        }
        pairup(bit(e.t)-1,n+one_double);
    }
    void complete(){
        if(!one_double){attach();return;}
        // x (index n) occurs on one pair F, and completes the original
        // singleton with a second centre. Add x before assigning those centres.
        Basis old=e;
        int s=countr_zero(old.row[0]);
        Mask near=bit(s)|g.v[s];
        each(j,g.v[s])near|=g.v[j];
        for(int f=1;f<T;++f){
            Mask ends=old.row[f];
            if(ends&near)continue;
            each(i,ends|bit(s))g.set(n,i);
            b.add(ends|bit(n));
            e=Basis{};
            e.add(bit(s)|bit(n));
            for(int j=1;j<T;++j)if(j!=f)e.add(old.row[j]);
            attach();
            b.pop();
            each(i,ends|bit(s))g.drop(n,i);
        }
    }

    int best;
    Mask choice;
    // Least number of still open pairs in a colouring of the current graph.
    void select(const Graph&ed,const Graph&open,Mask required,Mask possible,
                Mask chosen,Mask risk,int cost){
        if(cost>=best)return;
        if(!required){best=cost;choice=chosen;return;}
        if(cost+1==best)possible&=~risk;
        Mask pick=~Mask(0);
        each(j,required){
            Mask x=b.row[j]&possible;
            if(!x)return;
            if(popcount(x)<popcount(pick)){pick=x;if(popcount(pick)==1)break;}
        }
        each(i,pick)select(ed,open,required&~b.at[i],possible&~ed.v[i],
                           chosen|bit(i),risk|open.v[i],cost+popcount(open.v[i]&chosen));
    }
    void search(Graph&ed,const Graph&avail,int depth){
        ++stats[1];
        if((depth==2||depth==6||depth==10)&&!ed.parity()){
            ++stats[2];
            return;
        }
        Graph h=avail;
        for(int i=n;i<N;++i){
            Mask f=bit(i)|ed.v[i];
            each(j,ed.v[i])f|=ed.v[j];
            Mask r=f;
            each(j,f)r|=ed.v[j];
            each(j,r&h.v[i]&(bit(i)-1))h.drop(i,j);
        }
        best=600;
        select(ed,h,bit(T)-1,bit(N)-1,0,0,0);
        if(!best)return;
        if(best==600){
            ++stats[3];
            if(ed.parity()){
                ++stats[4];
                for(int i=0;i<N;++i)cout<<ed.v[i]<<" ";
                cout<<"\n";
            }
            return;
        }
        // At least one of the chosen colouring's open pairs must be added.
        Mask u=choice;
        each(i,u&~(bit(n)-1))each(j,h.v[i]&u&(bit(i)-1)){
            h.drop(i,j);
            ed.set(i,j);
            search(ed,h,depth+1);
            ed.drop(i,j);
        }
    }
    void solve(){
        ++stats[0];
        assert(b.t==T&&!g.square());
        Graph open;
        open.n=N;
        for(int i=n;i<N;++i)for(int j=0;j<i;++j)
            if(!one_double||j<=n)open.set(i,j);
        search(g,open,0);
    }
    // Append mutually distant pairs to the next centre.
    void assign(Mask todo,int c,Mask slots,Mask group,Mask candidates){
        if(c+1==N&&todo&&((todo&candidates)!=todo))return;
        if(popcount(todo)<N-c-1)return;
        each(j,slots)if(have[j]&(slots^bit(j)))return;
        if(c+1<N||!todo){
            each(j,slots){have[j]|=slots^bit(j);g.set(c,j);}
            each(i,group)b.add(e.row[i]|bit(c));
            pairup(todo,c+1);
            for(Mask a=group;a;a&=a-1)b.pop();
            each(j,slots){have[j]^=slots^bit(j);g.drop(c,j);}
        }
        if(one_double&&popcount(group)==2)return;
        each(i,candidates)assign(todo^bit(i),c,slots|e.row[i],
                                group|bit(i),candidates&allowed[i]);
    }
    void pairup(Mask todo,int c){
        if(!todo){if(c==N)solve();return;}
        if(c>=N||N-c>popcount(todo))return;
        int i=countr_zero(todo);
        assign(todo^bit(i),c,e.row[i],bit(i),allowed[i]&todo);
    }
};

int main(int argc,char**argv){
    assert(argc==2||argc==3);
    one_double=string(argv[1])=="double";
    T=one_double?13:stoi(argv[1]);
    assert(T==12||T==13);
    if(argc==2){forms();return 0;}
    N=stoi(argv[2]);
    assert(N>=21&&N<=30);
    int k=0;
    array<Count,5> total{};
    while(true){
        Complete f;
        if(!f.read())break;
        f.complete();
        for(int i=0;i<5;++i)total[i]+=f.stats[i];
        if(++k%100==0)cerr<<"row "<<k<<" "<<total[0]<<" "<<total[1]<<" "<<total[4]<<"\n";
    }
    cerr<<"T N forms centres nodes early terminals unresolved\n";
    cerr<<argv[1]<<" "<<N<<" "<<k;
    for(Count x:total)cerr<<" "<<x;
    cerr<<"\n";
    assert(k>0);
    return total[4]!=0;
}
