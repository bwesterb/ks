// Affine equations for 057zzaj. Each wedge uses one variable
// indexed by the unordered endpoints. Point records the size of
// each stack (wedge labels, Gaussian pivots, known path products).
struct Signs {
    static constexpr int limit=436;
    using Row=array<uint64_t,7>;
    struct Pair {int a,b,f;};
    struct Point {int count,used,paths;};
    int wedge[30][30]{};
    Pair value[900]{};
    bool busy[limit]{};
    Row table[limit];
    int pinned[limit],fresh[limit];
    Point p{};
    void rollback(Point prev){
        while(p.used>prev.used)busy[pinned[--p.used]]=false;
        while(p.paths>prev.paths)value[fresh[--p.paths]]={};
        p.count=prev.count;
    }
    bool impose(int a,int b,int c,int d,int f){
        Row w{};
        w[0]=f;
        for(int i:{a,b,c,d})if(i)w[i>>6]^=uint64_t(1)<<(i&63);
        for(int j=p.count>>6;j>=0;j--)while(w[j]){
            int k=64*j+63-countl_zero(w[j]);
            if(!k)return false;
            if(!busy[k]){
                table[k]=w;
                pinned[p.used++]=k;
                busy[k]=true;
                return true;
            }
            for(int t=0;t<=j;t++)w[t]^=table[k][t];
        }
        return true;
    }
    bool path(int i,int x,int y,int j){
        int a=wedge[i][y],b=wedge[x][j],f=(i>y)^(x>j);
        if(i==j)return impose(a,b,0,0,f);
        int h=30*min(i,j)+max(i,j);
        Pair v=value[h];
        if(v.a)return impose(a,b,v.a,v.b,v.f^f);
        value[h]={a,b,f};fresh[p.paths++]=h;
        return true;
    }
    void add_wedge(int i,int j){
        ++p.count;
        assert(p.count<limit);
        wedge[i][j]=wedge[j][i]=p.count;
    }
    bool start(){
        rollback({});
        for(int x=0;x<n;x++)for(Mask m=g[x];m;m&=m-1)
            for(Mask q=m&(m-1);q;q&=q-1)add_wedge(low(m),low(q));
        for(int x=0;x<n;x++)for(Mask v=g[x]&(bit(x)-1);v;v&=v-1){
            int y=low(v);
            for(Mask a=g[x]&~bit(y);a;a&=a-1)
                for(Mask b=g[y]&~bit(x);b;b&=b-1)
                    if(!path(low(a),x,y,low(b)))return false;
        }
        return true;
    }
    // Called before inserting the edge. For every new wedge both
    // endpoints were distinct and had no old common neighbour.
    // The new edge can be the middle edge or an end of a new walk.
    bool extend(int x,int y){
        assert(!(g[x]&bit(y)));
        for(Mask a=g[x];a;a&=a-1)add_wedge(low(a),y);
        for(Mask b=g[y];b;b&=b-1)add_wedge(low(b),x);
        for(Mask a=g[x];a;a&=a-1){
            int i=low(a);
            for(Mask b=g[y];b;b&=b-1)if(!path(i,x,y,low(b)))return false;
            for(Mask b=g[i]&~bit(x);b;b&=b-1)if(!path(y,x,i,low(b)))return false;
        }
        for(Mask b=g[y];b;b&=b-1){
            int j=low(b);
            for(Mask a=g[j]&~bit(y);a;a&=a-1)if(!path(x,y,j,low(a)))return false;
        }
        return true;
    }
} signs;
