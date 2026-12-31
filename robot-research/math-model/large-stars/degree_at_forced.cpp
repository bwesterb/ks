// 057zzah, 057zzai. Degree of a ray on 25 real rays forcing four ones.
// Include the relabelling and angular tools of 051k and 057zzaf.
#include <ctime>
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
#include "real_path_signs.hpp"
#include "place_horizontals.hpp"
constexpr int limit=16;
struct StatsS{
    uint64_t bare=0,live=0,nodes=0,leaves=0,tests=0;
    void print(){cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<" bare "<<bare<<" live "<<live<<" nodes "<<nodes<<" leaves "<<leaves<<" tests "<<tests<<endl;}
} active;
int order,duals,wings;
struct SolverX {
    int n,k;
    Mask N;
    Graph base;
    vector<Mask> c,rows,pairs;
    Mask mate[limit]{},invalid=0,allpairs=0;
    int frequency[limit]{},maxdeg[limit]{},minimum=3;
    vector<pair<int,int>> swaps;
    set<Graph> seen;
    SolverX(const Graph& g,int n,int k):n(n),k(k),N(bit(n)-1),base(g){
        active.bare++;
        for(int i=0;i<n;i++){
            for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask q=g[i]&g[j];
                if(!q||q<bit(j)){
                    Mask s=bit(i)|bit(j)|q;
                    c.push_back(s);
                    if(!q){pairs.push_back(s);mate[i]=bit(j);mate[j]=bit(i);}
                }
            }
            for(int j=0;j<i;j++)if(!((g[i]^g[j])&~(bit(i)|bit(j))))swaps.emplace_back(i,j);
        }
        assert(int(pairs.size())==k);
        if(n==15&&wings==4){
            int total=wings+int(c.size());
            if(total==11)minimum=4;
            if(total==11&&c.size()-k<3)return;
            for(Mask a:c)for(Mask b=a;b;b&=b-1)frequency[first(b)]++;
            for(Mask a:pairs)allpairs|=a;
            for(int i=0;i<n;i++){
                maxdeg[i]=8+int(frequency[i]==4)-int(bool(mate[i]));
                if(frequency[i]>total-9)invalid|=bit(i);
                if(frequency[i]==total-9){
                    int lone=0,sum=0;
                    for(Mask a=g[i];a;a&=a-1){
                        int j=first(a);
                        if(frequency[j]>=4)invalid|=bit(i);
                        if(frequency[j]==1)lone++;
                        sum+=frequency[j]-1;
                    }
                    if(lone>=2 || sum>6)invalid|=bit(i);
                }
            }
        }
        color(0,0);
        sort(rows.begin(),rows.end(),[](Mask x,Mask y){return size_of(x)<size_of(y);});
        if(rows.empty()||size_of(rows.back())<5)return;
        active.live++;
        visit(g,Graph{},N,rows);
    }
    void color(Mask y,Mask x){
        Mask q=0;
        for(Mask t:c)if(!(t&y)){
             Mask s=t&~x;
             if(!s)return;
             if(!q||size_of(s)<size_of(q))q=s;
        }
        if(!q){rows.push_back(y);return;}
        for(Mask a=q;a;a&=a-1)color(y|(a&-a),x|base[first(a)]);
    }
    // Relabel after adjoining a distinct formal label to each
    // pair and a looped centre. No geometric assumptions on the
    // labels enter this isomorphism test.
    void leaf(const Graph& g,const vector<Mask>& rows){
        active.leaves++;
        Graph keyg=g;
        keyg[n+k]=bit(n+k);
        for(int i=0;i<k;i++) {
            for(Mask a=pairs[i];a;a&=a-1)link(keyg,n+i,first(a));
            link(keyg,n+i,n+k);
        }
        if(!seen.insert(key(keyg,n+k+1)).second)return;
        Linear raw;if(!raw.reduce(g,n))return;
        active.tests++;
        Mask candidates=N;
        if(n==15)for(Mask s:rows)candidates&=s;
        if(n==15&&wings==4)candidates&=~neighbours(g,invalid);
        Frame examine(wings,n,k,int(c.size()),base,g,candidates);
    }
    // A real extension keeps some independent selections and
    // eliminates the rest. P contains all still possible marks.
    void visit(const Graph& g,Graph ban,Mask P,const vector<Mask>& c){
        active.nodes++;if(active.nodes%1000000==0)active.print();
        Graph edge{};
        for(int i=0;i<n;i++)if(size_of(g[i])+int(bool(mate[i]))>6)P&=~g[i];
        Mask can=N;
        if(n==15&&wings==4){
            P&=~neighbours(g,invalid);
            for(int i=0;i<n;i++){
                if(size_of(g[i])>maxdeg[i])return;
                if(size_of(g[i])==maxdeg[i])can&=~bit(i);
            }
        }
        if(size_of(P)<minimum || (minimum==4&&size_of(P&~allpairs)<3))return;
        for(int i=0;i<n;i++){
            Mask d=neighbours(g,g[i]);
            if(can&bit(i))edge[i]=can&~(g[i]|d|neighbours(g,d)|ban[i]);
        }
        for(auto[i,j]:swaps){
            Mask q=((g[i]^g[j])|edge[i]|edge[j])&~(bit(i)|bit(j));
            Mask b=q&-q;
            if((g[j]&b)&&!(b&(g[i]|edge[i])))return;
        }
        // Along a contact between two pairs the squared overlap
        // with the distinguished ray strictly orders the choices.
        Mask set=0;for(Mask s:pairs)set|=s;
        while(set){
            Mask q=0;
            for(Mask a=set;a;a&=a-1)q|=(g[first(mate[first(a)])]&set)&~bit(first(a));
            if(set==q)return;
            set=q;
        }
        // A kept selection must contain at least three marks.
        // Each such selected ray needs a blocked context.
        Mask row=0,nxt=0,P0=P;
        int low=999;
        bool potential=false;
        for(Mask s:c){
            Mask u=P&s;
            if(size_of(u)<minimum||size_of(s)<5)u=0;
            if(u){
                Mask v=0;
                for(Mask t:this->c)if(t&u){
                    Mask z=t&s,a=t&~s;
                    while(a&&(s&~z&(g[first(a)]|edge[first(a)])))a&=a-1;
                    if(!a)v|=z;
                }
                u=size_of(v)>=minimum && (minimum==3||size_of(v&~allpairs)>=3)?v:0;
            }
            if(u)potential=true;
            if(u==P)continue;
            int k=0;
            for(Mask a=s;a&&k<low;a&=a-1)k+=size_of(edge[first(a)]&a);
            if(!k){
                if(!u)return;
                P=u;
            }else{
                k+=bool(u);
                if(k<low){low=k;row=s;nxt=u;}
            }
        }
        if(!potential)return;
        if(!Search::strict(g,n))return;
        if(P!=P0){visit(g,ban,P,c);return;}
        if(low==999){leaf(g,c);return;}
        for(Mask a=row;a;a&=a-1){
            int i=first(a);
            for(Mask b=edge[i]&a;b;b&=b-1){
                int j=first(b);
                Mask e=bit(i)|bit(j);
                Graph h=g;link(h,i,j);
                vector<Mask> d;d.reserve(c.size());
                for(Mask s:c)if((s&e)!=e)d.push_back(s);
                if(!d.empty()&&size_of(d.back())>=5)visit(h,ban,P,d);
                link(ban,i,j);
            }
        }
        // The row may survive only if these are all its possible
        // marks. Every edge within the row is now forbidden.
        if(nxt)visit(g,ban,nxt,c);
    }
};
// The initial active graph consists of full triangles, followed
// by independent pair contexts. The pairs form a matching.
struct Gen{
    set<Graph> seen;
    void visit(const Graph&g,int n,int t,int k,Mask dual){
        if(!seen.insert(key(g,n)).second)return;
        if(n==order && k==duals && t+k>=5 && (n!=15 || wings+t+k>=11)){
            SolverX z(g,n,k);
        }
        if(k && (k==duals || n+2*(duals-k)<order))return;
        Mask far[limit]{};
        for(int i=0;i<order;i++) {
            Mask w=bit(i);
            for(int j=0;j<3;j++)w|=neighbours(g,w);
            far[i]=(bit(order)-bit(i))&~w;
        }
        for(int i=0;i<=n&&i<order;i++){
            int u=max(i+1,n);
            for(Mask a=far[i]&(bit(u+1)-1);a;a&=a-1){
                int j=first(a),v=max(u,j+1);
                Graph h=g;link(h,i,j);
                if(k<duals&&!(dual&(bit(i)|bit(j))))visit(h,v,t,k+1,dual|bit(i)|bit(j));
                if(!k)for(Mask s=far[i]&far[j]&(bit(v+1)-1);s;s&=s-1){
                    Graph z=h;
                    int l=first(s);
                    link(z,i,l);link(z,j,l);
                    visit(z,max(v,l+1),t+1,k,dual);
                }
            }
        }
    }
};
}
int main(int argc,char**argv){
    assert(argc==4);
    order=stoi(argv[1]);wings=stoi(argv[2]);duals=stoi(argv[3]);
    assert(order==14||order==15);
    assert(order==14?(wings==4||wings==5):(wings==3||wings==4));
    assert(duals>=2 && duals<=5);
    Gen root;
    root.visit(Graph{},0,0,0,0);
    active.print();
    st.print();
    assert(st.open==0);
}
