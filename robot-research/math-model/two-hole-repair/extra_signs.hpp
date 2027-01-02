// 107zzr and 107zzo. Impose determinant signs on new edges using
// coordinates in the elimination of the original triangle graph.
// Include after the Linear checker and the binary row operations.
#pragma once
struct Kernel{
    Row val[448],dots[30][30],normal[30][30];
    int mate[30][30],d;
    Row pivots[sign_bits],used;
    long long edges=0,rejected=0,large=0,skips=0;
    int maxrank=0,maxd=0;
    bool add(Row a){
        if(!a)return true;
        if(a==1)return false;
        int pos=highbit(a);
        while(used&(one<<pos)){
            a^=pivots[pos];
            if(!a)return true;
            if(a==1)return false;
            pos=highbit(a);
        }
        pivots[pos]=a;
        used|=one<<pos;
        return true;
    }
    // Fix representative signs on an independent set of path supports.
    void orient(Linear& lin,const Graph& g,int n){
        Mask base[30]{};
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            int a=lin.basis[i][j];if(!a)continue;
            Mask h=bit(i)|bit(j)|(g[i]&g[j]);
            while(h){
                int b=first(h);
                if(!base[b]){
                    base[b]=h;
                    // Three indices 0 cancel the constant 1.
                    assert(lin.sys.insert(a,0,0,0,1));
                    break;
                }
                h^=base[b];
            }
        }
    }
    // Express old two-path signs and known dot signs in independent bits.
    void prepare(const Linear& lin,const Graph& g,int n){
        val[0]=1;d=1;
        for(int i=1;i<lin.m;i++){
            if(!lin.sys.used[i]){
                if(d==sign_bits){++skips;return;}
                val[i]=one<<d++;
            }else{
                auto &coeff=lin.sys.table[i];
                Row u=0;
                for(int j=0;j<=(i>>6);++j){
                    uint64_t terms=coeff[j];
                    if(j==(i>>6))terms^=uint64_t(1)<<(i&63);
                    EACH(t,terms)u^=val[(j<<6)+countr_zero(t)];
                }
                val[i]=u;
            }
        }
        maxrank=max(maxrank,d);
        Graph known{};
        for(int i=0;i<n;++i){
            fill_n(dots[i],n,Row(0));
            for(int j=0;j<n;++j)if(lin.basis[i][j])normal[i][j]=val[lin.basis[i][j]]^(i>j);
            EACH(v,g[i])mate[i][first(v)]=first(g[i]&g[first(v)]);
        }
        for(int x=0;x<n;x++)EACH(s,g[x]&(bit(x)-1)){
            int y=first(s);
            EACH(i,g[x]&~bit(y)){
                int z=first(i);
                EACH(j,g[y]&~bit(x)){
                    int w=first(j);
                    if(z!=w){dots[z][w]=dots[w][z]=normal[z][y]^normal[x][w];known[z]|=bit(w);known[w]|=bit(z);}
                }
            }
        }
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(!((known[i]|g[i])&bit(j))){
            if(d==sign_bits){++large;return;}
            dots[i][j]=dots[j][i]=one<<d++;
        }
        maxd=max(maxd,d);
    }
    // Use all three-path tests with exactly this new edge.
    bool extend(const Graph& g,int x,int y){
        if(d==sign_bits)return true; // Optional early test, the final check is independent.
        EACH(i,g[x]){
            int z=first(i),v=mate[x][z];
            Row u=normal[x][z]^dots[y][v];
            EACH(j,g[y]){
                int w=first(j),t=mate[y][w];
                if(!add(u^normal[w][y]^dots[x][t]^dots[z][w]))return false;
            }
        }
        for(int a=0;a<2;++a,swap(x,y))EACH(i,g[y]){
            int v=first(i),u=mate[y][v];
            Row xy=normal[v][y]^dots[x][u];
            EACH(j,g[v]&~bit(y)&~bit(u)){
                int z=first(j);
                if(!add(xy^normal[y][z]^dots[x][z]))return false;
            }
        }
        return true;
    }
    // Sign of (a cross b) dot c, for a-c-b in the augmented graph.
    Row orientPath(const Graph& g,int a,int c,int b){
        if(g[c]&bit(a))return normal[c][a]^dots[mate[c][a]][b];
        if(g[c]&bit(b))return normal[b][c]^dots[mate[c][b]][a];
        int z=first(g[a]);
        return dots[z][b]^normal[a][z]^dots[mate[a][z]][c];
    }
    // Impose every three-path test newly created by the edge xy.
    bool extendAll(const Graph& g,const Graph& h,int x,int y,int n){
        if(d==sign_bits){
            Graph added=h;
            added[x]|=bit(y);added[y]|=bit(x);
            return Linear().reduce(added,n);
        }
        EACH(i,h[x]){
            int z=first(i);
            Row u=orientPath(g,z,x,y);
            EACH(j,h[y]){
                int w=first(j);
                if(!add(u^orientPath(g,x,y,w)^dots[z][w]))return false;
            }
        }
        for(int a=0;a<2;++a,swap(x,y))EACH(i,h[y]){
            int v=first(i);
            Row xy=orientPath(g,x,y,v);
            EACH(j,h[v]&~bit(y)){
                int z=first(j);
                if(!add(xy^orientPath(g,y,v,z)^dots[x][z]))return false;
            }
        }
        return true;
    }
    bool check(const Graph& g,int x,int y){used=0;++edges;return extend(g,x,y);}
};
