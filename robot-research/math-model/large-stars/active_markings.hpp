// 057zv, 057zw and 057zza. The graph on F, its integer
// weights, trial selections and automorphisms.
#pragma once
struct Graph{
    B g[n],inside;
    vector<B>tri,edges,trans;
    void prepare(){
        inside=0;tri.clear();edges.clear();trans.clear();
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(bit(j)&g[i]){
            B pair=bit(i)|bit(j),c=g[i]&g[j];
            if(!c)edges.push_back(pair);
            else if(low(c)>j){tri.push_back(pair|c);inside|=pair|c;}
        }
        assert(edges.size()<32);
        for(B u=0;u<=F;u++){
            bool ok=true;
            for(B f=u;f;f&=f-1)if(u&g[low(f)]){ok=false;break;}
            if(ok)for(B b:tri)if(!(u&b)){ok=false;break;}
            if(ok)trans.push_back(u);
        }
    }
    bool meets(B u,B fields)const{
        for(B v=fields;v;v&=v-1)if(!(u&edges[low(v)]))return false;
        return true;
    }
    // A marked edge xy forces strictly smaller squared projection
    // at every other neighbour of x than at y, and vice versa.
    bool dag(B marks)const{
        B adj[n]{};
        for(B f=marks;f;f&=f-1){
            B e=edges[low(f)];int x=low(e),y=low(e&(e-1));
            adj[y]=g[x]&~bit(y);adj[x]=g[y]&~bit(x);
        }
        B left=F;
        while(left){
            B ready=0;
            for(B f=left;f;f&=f-1)if(!(adj[low(f)]&left))ready|=bit(low(f));
            if(!ready)return false;
            left&=~ready;
        }
        return true;
    }
};
Graph graph;
// Weight-one rays form a bipartite graph. Every other ray is
// perpendicular to at most two of them.
bool cone(B S){
    for(auto adj:graph.g)if(popcount(adj&S)>2)return false;
    B left=S,a=0,b=0;
    while(left){
        B z=bit(low(left));
        B* colour=&a;
        while(z){
            if(z&(colour==&a?b:a))return false;
            z&=left;
            left&=~z;
            *colour|=z;
            B v=0;
            for(B f=z;f;f&=f-1)v|=graph.g[low(f)]&S;
            z=v;
            colour=colour==&a?&b:&a;
        }
    }
    return true;
}
// Propagate weights in every triple and marked pair. A weight
// cannot vanish. Zero in this array denotes an unknown weight.
int w[n];
bool weights(B S,B marked){
    fill(w,w+n,0);
    for(B f=S;f;f&=f-1)w[low(f)]=1;
    vector<B>blocks=graph.tri;
    for(B f=marked;f;f&=f-1)blocks.push_back(graph.edges[low(f)]);
    bool change;
    do{
        change=false;
        for(B b:blocks){
            int sum=1;B missing=0;
            for(B f=b;f;f&=f-1){
                int j=low(f);
                if(w[j])sum-=w[j];
                else missing|=bit(j);
            }
            if(!missing&&sum)return false;
            if(popcount(missing)==1){
                if(!sum)return false;
                w[low(missing)]=sum;
                if(sum==1)S|=missing;
                change=true;
            }
        }
    }while(change);
    return cone(S);
}
// F choices covering the triples, and candidates restoring a
// vertex deletion or an extra edge deletion in the F graph.
struct Trial{
    B choice,hit;
};
Trial valid[1<<n],drop[n][1<<n],need[31][1<<n];
int nv,nd[n],ne[31];
B unavoidable;
void matrix(){
    nv=0;fill(nd,nd+n,0);fill(ne,ne+31,0);
    for(B p=0;p<=F;p++){
        B missed=F;bool ok=true;
        for(B b:graph.tri){
            if(popcount(p&b)>1){ok=false;break;}
            if(!(p&b))missed&=b;
        }
        if(!ok||!missed)continue;
        B hit=0,bad=0;
        for(int i=0;i<int(graph.edges.size());i++){
            B b=graph.edges[i];
            if(p&b)hit|=bit(i);
            if((p&b)==b)bad|=bit(i);
        }
        if(bad){
            if(missed==F&&popcount(bad)==1){
                int j=low(bad);need[j][ne[j]++]={p,hit};
            }
        }else{
            if(missed==F)valid[nv++]={p,hit};
            for(B f=missed&~p;f;f&=f-1){
                int j=low(f);drop[j][nd[j]++]={p,hit};
            }
        }
    }
    unavoidable=0;
    for(int j=0;j<int(graph.edges.size());j++)if(!ne[j])unavoidable|=bit(j);
}
struct Sym{
    B image[32],vertex[n];
    B map(B a,const B* f){
        B y=0;
        for(B t=a;t;t&=t-1)y|=f[low(t)];
        return y;
    }
};
vector<Sym> sym;
int perm[n]{};
void extend(int i,B left,bool id){
    if(i==n){
        if(id)return;
        Sym a{};
        for(int j=0;j<n;j++)a.vertex[j]=bit(perm[j]);
        int k=0;
        for(B p:graph.edges){
            B q=a.map(p,a.vertex);
            auto it=find(graph.edges.begin(),graph.edges.end(),q);
            assert(it!=graph.edges.end());
            a.image[k++]=bit(it-graph.edges.begin());
        }
        sym.push_back(a);return;
    }
    for(B f=left;f;f&=f-1){
        int j=low(f);
        if(popcount(graph.g[i])!=popcount(graph.g[j]))continue;
        bool ok=true;
        for(int k=0;k<i;k++)if(bool(graph.g[i]&bit(k))!=bool(graph.g[j]&bit(perm[k]))){ok=false;break;}
        if(!ok)continue;
        perm[i]=j;
        extend(i+1,left^bit(j),id&&i==j);
    }
}
