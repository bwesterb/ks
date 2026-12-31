// Five untouched bases at a forced one in ten geometric bases.
#define KS_MORE_REPLAY
#include "../azimuth-order/more_sweep.cpp"
struct Ten:General {
    // Specialise General::init to horizontal multiplicity one.
    // The full uncolourability and order bounds are omitted.
    int init(){
        for(int i=0;i<V;i++){
            residue[i]=quadrant[i]=0;adj[i]=initial[0][i]=initial[1][i]=0;
        }
        nodes=0;allow={};edges=rows=0;
        ns=0;m=0;h=2*f.q-2;
        for(int i=0;i<f.q;i++){
            int u=horizontal(2*i),v=horizontal(2*i+1);
            triple(X,u,v);
            int k=f.start[i];
            quadrant[u]=(k+1)%4;quadrant[v]=k%4;
            residue[u]=residue[v]=f.id[i];
        }
        for(int i=0;i<15;i++){
            int a=map[i]=d.same>>i&1?map[i-4]:m++;
            quadrant[a]=i%4;residue[a]=f.rid[i];
            if(f.pair[i]>=0)link(a,horizontal(f.pair[i]));
        }
        nh=m;
        for(int j=0;j<15;j++)base[j]=map[f.t[j]];
        for(int j=0;j<5;j++)triple(base[3*j],base[3*j+1],base[3*j+2]);
        for(int t=f.ordinary;t;t&=t-1){
            int i=low(t);if(!d.mul[i])continue;
            int y=H+h++;
            quadrant[y]=(i+1)%4;residue[y]=f.rid[i];
            link(X,y);link(y,map[i]);
            add(y,i%4,f.rid[i],-1,-1,map[i]);
        }
        assert(m+3+h==d.N && ns+5+f.q==d.T&&H+h<=X);
        int tri=0;
        for(int i=0;i<V;i++)if(adj[i])for(int j=0;j<i;j++)if(adj[j]){
            Z g=adj[i]&adj[j];if(g&(g-1))return 1;
            if(g&&(adj[i]&bit(j)))tri++;
        }
        if(tri!=3*d.T)return 1;
        initial_signs();fill_n(possible_mask,m,0);
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            index[i][j]=-1;
            if(residue[i]==residue[j]||(initial[0][i]&bit(j))||!possible(i,j))continue;
            assert(edges<E);
            index[i][j]=edges;
            from[edges]=i;
            to[edges]=j;
            allow.set(edges++);possible_mask[i]|=bit(j);possible_mask[j]|=bit(i);
        }

        if(!probe())return 2;
        if(!search(allow,{},true))return 3;
        return 4;
    }
};
static Ten st;
int main(){
    Z forms[3][3]{},stages[3][5]{},nodes[3]{},count=0;
    // Every paired group has at least one anchor on each line.
    // The t=5 unpaired sides each have a single private anchor.
    while(f.read()){
        if(f.q>2)continue;
        ++count;
        if(f.size[0]<2||(f.q==2&&f.size[1]<2))continue;
        for(int r=f.repeated;;r=(r-1)&f.repeated){
            d={};d.same=r;d.T=10;d.N=31-f.q-cnt(r);d.ah=5-f.q;
            for(int t=f.ordinary;t;t=(t-1)&f.ordinary)if(cnt(t)==d.ah){
                for(int i=0;i<15;i++)d.mul[i]=(t>>i)&1;
                ++forms[f.q][cnt(r)];
                int code=st.init();++stages[f.q][code];nodes[f.q]+=st.nodes;
                if(code==4)report();
            }
            if(!r)break;
        }
    }
    assert(cin.eof()&&count==8114+572);
    for(int q=1;q<=2;q++){
        cerr<<"multiplicity "<<q<<" forms";
        for(auto h:forms[q])cerr<<" "<<h;
        cerr<<" stages";
        for(int i=1;i<=4;i++)cerr<<" "<<stages[q][i];
        cerr<<" nodes "<<nodes[q]<<endl;
    }
    return stages[1][4]||stages[2][4]?1:0;
}
