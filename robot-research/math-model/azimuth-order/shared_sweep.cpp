// 057zf. C++17. Read the output of shared_orders.py.
#define KS_NO_PROJECTION_MAIN
#include "projection_signs.cpp"

// Group residues and the 15 occurrence indices. Occurrence k has
// quadrant k modulo 4. pair[k] is the horizontal normal at a paired
// group, or -1 at a singleton position.
struct Frame {
    int t[15], rid[15], pair[15], group[15], pairs, ng;
    int start[2];
    int repeated,ordinary;
    int horizontal(int v)const{return v<2?X+1+v:H+v-2;}
    bool read(){
        if(!(cin>>pairs>>ng))return false;
        assert((pairs==1||pairs==2)&&1<=ng&&ng<=15);
        int k=0,b=0;
        repeated=ordinary=0;
        for(int i=0;i<ng;i++){
            cin>>group[i];
            int x=group[i];assert(k+x<=15);
            if(x==1){
                ordinary|=1<<k;
                pair[k]=-1;rid[k]=i;k++;
            } else {
                assert(2<=x&&x<=5);
                assert(b<2);start[b]=k;
                if(x==5)repeated|=1<<(k+4);
                for(int j=0;j<x;++j){
                    rid[k]=i;pair[k]=2*b+j%2;k++;
                }
                b++;
            }
        }
        assert(k==15&&b==pairs);
        for(int& i:t){cin>>i;assert(cin&&0<=i&&i<15);}
        return true;
    }
};
struct Params{
    int same,paired,joint,single,doubled;
};
struct Counts {
    Z attempts=0, skip=0, pass=0, last=0, remain=0;
    Z total0=0, total1=0, total2=0;
} stats[3];

struct Extended:Search{
    // Incremental first pass. Add each new walk through the last
    // edge when it is inserted. After a successful first pass we
    // recompute everything from the root using the original search.
    struct State {
        Z v[2][V];
    };
    void block(Bits& a, int u,int v)const {
        if(u>=m||v>=m||u==v)return;
        int k=u<v?index[u][v]:index[v][u];
        if(k>=0)a.clear(k);
    }
    bool path(State& state,Bits& a,int u,int i,int j,int v)const {
        block(a,u,v);
        if(i>=m||j>=m)return true;
        int sc=side[u][j]*side[i][v];
        assert(sc);
        int p=sc<0;
        if(state.v[p^1][u]&bit(v))return false;
        state.v[p][u]|=bit(v);
        state.v[p][v]|=bit(u);
        return true;
    }
    // New edge i--j in the middle.
    bool middle(State& state,Bits& a,int i,int j)const {
        for(Z t=adj[i]^bit(j);t;t&=t-1)
            for(Z u=adj[j]^bit(i);u;u&=u-1)
                if(!path(state,a,low(t),i,j,low(u)))return false;
        return true;
    }
    // New edge i--j at the end. Block both triangles and squares.
    bool ending(State& state,Bits& a,int i,int j)const{
        for(Z t=adj[i]^bit(j);t;t&=t-1){
            int k=low(t);
            block(a,k,j);
            for(Z v=adj[k]^bit(i);v;v&=v-1)
                if(!path(state,a,low(v),k,i,j))return false;
        }
        return true;
    }
    bool recurse(const State& state,Bits available,Bits selected,int first) {
        Bits split;
        int best=E+1;
        while(first<rows&&(clauses[first]&selected).any())++first;
        if(first==rows)return true;
        for(int i=first;i<rows;i++){
            if((clauses[i]&selected).any())continue;
            Bits t=clauses[i]&available;
            int len=t.count();
            if(len==0)return false;
            if(len<best){best=len;split=t;if(len==1)break;}
        }
        while(split.any()){
            ++nodes;
            int k=split.first();
            split.clear(k);available.clear(k);
            int i=from[k],j=to[k];
            link(i,j);
            Bits child=available,used=selected;used.set(k);
            State next=state;
            bool hit=middle(next,child,i,j)&&ending(next,child,i,j)&&ending(next,child,j,i)
                &&recurse(next,child,used,first);
            unlink(i,j);
            if(hit)return true;
        }
        return false;
    }
    bool begin(){
        State state;
        ++nodes;
        for(int p:{0,1})copy_n(initial[p],V,state.v[p]);
        Bits a=allow;
        for(int i=0;i<m;i++)for(Z t=adj[i]&(bit(m)-bit(i+1));t;t&=t-1)
            if(!middle(state,a,i,low(t)))return false;
        return recurse(state,a,{},0);
    }
    int map[15],nh,ns;
    Z homes[5];
    struct Option{int y,a,b,z;};
    Option sidebase[5];
    // Stable counting sort on the length of a blocking clause.
    void sort_rows() {
        static Bits tmp[16000];
        static int length[16000];
        int offset[47]={};
        for(int i=0;i<rows;i++){
            int n=length[i]=clauses[i].count();
            assert(n<=45); // at most ten active choices
            offset[n+1]++;
        }
        for(int i=1;i<47;i++)offset[i]+=offset[i-1];
        for(int i=0;i<rows;i++)tmp[offset[length[i]]++]=clauses[i];
        copy_n(tmp,rows,clauses);
    }
    void add_row(Z sel) {
        record(sel);
        if(!clauses[rows-1].any()){
            // This assignment can never be blocked. One empty row suffices.
            rows=1;
            clauses[0]={};
        }
    }
    // At X=0, hor contains the horizontals chosen in paired groups.
    // The presence of z decides an unpaired horizontal. Active indices
    // below nh are already assigned when the five triples are met.
    void collect(Z hor,int t,Z sel){
        if(rows&&!clauses[0].any())return;
        if(t==5+ns){
            for(Z b=sel;b;b&=b-1)if(adj[low(b)]&sel)return;
            add_row(sel);return;
        }
        if(t<5) {
            for(int j=0;j<3;j++){
                int x=base[3*t+j];
                if(adj[x]&(hor|sel))continue;
                collect(hor,t+1,sel|bit(x));
            }
            return;
        }
        if(t==5)for(Z group:homes)if(__builtin_popcountll(group&sel)!=1)return;
        auto& o=sidebase[t-5];
        if(o.z>=0){
            if(sel&bit(o.z)){
                collect(hor,t+1,sel|bit(o.a));
                collect(hor,t+1,sel|bit(o.b));
            }else collect(hor,t+1,sel);
        } else if((hor&bit(o.y))||(sel&bit(o.a)))collect(hor,t+1,sel);
        else {
            if(o.a>=nh)collect(hor,t+1,sel|bit(o.a));
            collect(hor,t+1,sel|bit(o.b));
        }
    }
    // When no sides were omitted, also try X=1. Choose one active
    // option of each side. Double selections are rejected at the end.
    void with_pole(int t,Z selected){
        if(rows&&!clauses[0].any())return;
        if(t==5+ns){
            for(Z b=selected;b;b&=b-1)if(adj[low(b)]&selected)return;
            add_row(selected);return;
        }
        if(t<5) {
            for(int j=0;j<3;j++)
                with_pole(t+1,selected|bit(base[3*t+j]));
            return;
        }
        auto& o=sidebase[t-5];
        for(int i:{o.a,o.b})with_pole(t+1,selected|bit(i));
    }
    void addside(int y,int k,int r,int z,int joint) {
        int a=joint<0?m++:joint;
        int b=m++;
        quadrant[a]=k;quadrant[b]=(k+2)%4;
        residue[a]=residue[b]=r;
        sidebase[ns++]={y,a,b,z};
        triple(a,b,y);
    }
    // Merge repeated anchors, create sides, and check the initial
    // triangles and common neighbours before generating blocking rows.
    bool setup(const Frame& f,Params d) {
        for(int i=0;i<V;i++){
            residue[i]=quadrant[i]=0;adj[i]=initial[0][i]=initial[1][i]=0;
        }
        nodes=0;allow={};edges=rows=0;
        ns=0;m=0;h=2*f.pairs-2;
        for(int i=0;i<f.pairs;i++){
            int u=f.horizontal(2*i),v=f.horizontal(2*i+1);
            triple(X,u,v);
            int k=f.start[i];
            quadrant[u]=(k+1)%4;quadrant[v]=k%4;
            residue[u]=residue[v]=f.rid[k];
        }
        for(int i=0;i<15;i++){
            int a=map[i]=d.same>>i&1?map[i-4]:m++;
            quadrant[a]=i%4;residue[a]=f.rid[i];
            if(f.pair[i]>=0)link(a,f.horizontal(f.pair[i]));
        }
        nh=m;
        for(int j=0;j<15;j++)base[j]=map[f.t[j]];
        for(int j=0;j<5;j++){
            int a=base[3*j],b=base[3*j+1],c=base[3*j+2];
            triple(a,b,c);
            homes[j]=bit(a)|bit(b)|bit(c);
        }
        for(int i=0;i<2*f.pairs;i++)if(d.paired>>i&1){
            int k=f.start[i/2]+i%2;
            if(d.joint>=0)k=d.joint;
            addside(f.horizontal(i),k%4,f.rid[k],-1,d.joint>=0?map[k]:-1);
        }
        for(int i=0;i<15;i++)if(d.single>>i&1){
            int y=H+h++;
            quadrant[y]=(i+1)%4;residue[y]=f.rid[i];
            link(X,y);link(y,map[i]);
            addside(y,i%4,f.rid[i],map[i],-1);
            if(d.doubled>>i&1)addside(y,i%4,f.rid[i],map[i],-1);
        }
        assert(m<=25 && ns<=5 && H+h<=X);
        int tri=0; // sum over edges of the number of common neighbours
        for(int i=0;i<V;i++)if(adj[i])for(int j=0;j<i;j++)if(adj[j]){
            Z g=adj[i]&adj[j];if(g&(g-1))return false;
            if(g&&(adj[i]&bit(j)))tri++;
        }
        if(tri!=3*(5+f.pairs+ns))return false;
        initial_signs();
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            index[i][j]=-1;
            if(residue[i]==residue[j]||(initial[0][i]&bit(j))||!possible(i,j))continue;
            assert(edges<E);
            index[i][j]=edges;
            from[edges]=i;
            to[edges]=j;
            allow.set(edges++);
        }
        for(int i=0;i<1<<f.pairs;++i){
            Z hor=0;
            for(int j=0;j<f.pairs;j++)hor|=bit(f.horizontal(2*j+(i>>j&1)));
            collect(hor,0,0);
        }
        sort_rows();
        return true;
    }
};
#ifndef KS_NO_SWEEP_MAIN
static Extended st;
void run(const Frame& f,Params d){
    Counts& c=stats[f.pairs];
    ++c.attempts;
    if(!st.setup(f,d)){++c.skip;return;}
    bool hit=st.begin();
    c.total0+=st.nodes;
    if(!hit)return;
    ++c.pass;st.nodes=0;
    hit=st.search(st.allow,{},true);
    c.total1+=st.nodes;
    if(!hit)return;
    ++c.last;
    if(st.ns==6-f.pairs){
        st.with_pole(0,0);
        st.sort_rows();
        st.nodes=0;
        hit=st.begin();
        c.total2+=st.nodes;
    }
    if(hit){
        ++c.remain;
        cout<<f.pairs<<" "<<f.ng;
        for(int i=0;i<f.ng;i++)cout<<" "<<f.group[i];
        for(int i:f.t)cout<<" "<<i;
        cout<<" "<<d.same<<" "<<d.paired<<" "<<d.joint<<" "<<d.single<<" "<<d.doubled<<endl;
    }
}
int num(int n){return __builtin_popcount(n);}
// r identifies double anchors. p chooses paired horizontals with
// a side, j optionally identifies a side option with an anchor.
// a chooses attached singleton groups and t the two-side subset.
void enumerate(const Frame& f){
    int L=6-f.pairs;
    int D=f.repeated;
    for(int r=D;;r=(r-1)&D){
        for(int p=0;p<1<<(2*f.pairs);p++){
            int rem=3-f.pairs-num(r)-num(p);
            if(rem<0)continue;
            for(int j=-1;j<15;j++){
                if(j>=0&&!(rem>0&&f.pair[j]>=0&&(p>>f.pair[j]&1)))continue;
                int b=rem-(j>=0);
                if(j>=0)assert(num(p)==1);
                int O=f.ordinary;
                for(int a=O;;a=(a-1)&O){
                    int q=min(b,L-num(p)-num(a));
                    if(q>=0){
                        for(int t=q?a:0;;t=(t-1)&a){
                            if(num(t)<=q && (f.pairs!=1||r||p||t))run(f,{r,p,j,a,t});
                            if(!t)break;
                        }
                    }
                    if(!a)break;
                }
            }
        }
        if(r==0)break;
    }
}
int main(){
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Frame f;
    int records[3]={};
    while(f.read()){
        ++records[f.pairs];
        enumerate(f);
    }
    assert(cin.eof()&&records[1]==224&&records[2]==2227);
    cout<<"q forms structural_rejects second_pass with_pole unresolved nodes1 nodes2 nodes3\n";
    for(int q:{1,2}){
        auto& c=stats[q];
        cout<<q<<" "<<c.attempts<<" "<<c.skip<<" "<<c.pass<<" "<<c.last
            <<" "<<c.remain<<" "<<c.total0<<" "<<c.total1<<" "<<c.total2<<endl;
    }
    return stats[1].remain||stats[2].remain;
}
#endif
