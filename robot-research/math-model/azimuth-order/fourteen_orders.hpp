// 101zk. Sweep angular residues in the six untouched triangles.
struct Orders {
    struct Group {
        Mask labels=0;
        int x=-1,y=-1,i=-1,j=-1;
        int rel=0;
        int slot=0,phase=0;
    } g[18];
    // prev orders indistinguishable free anchors. next holds
    // quadrants immediately before each group crosses.
    int ng=0, prev[18], next[30], miss[6];
    int freq[4]{};
    State root;

    // Add all side choices, using either order when both are private.
    // The poles of unoccupied labels are fixed by their paired label.
    void output(){
        ++schedules;
        auto& pos=signs.pos;
        fill(pos,pos+N,-1);
        for(int u=0;u<ng;++u){
            Group e=g[u];
            int rank=e.slot;
            if(e.x>=0)pos[e.x]=next[e.x]*ng+rank;
            if(e.y>=0)pos[e.y]=next[e.y]*ng+rank;
            for(Mask s=e.labels;s;s&=s-1){
                int h=low(s), q=-1;
                if(e.x<0) q=e.phase+(h!=low(e.labels));
                else if(root.adj[h]&bit(e.x)) q=next[e.x];
                else if(e.y>=0 && root.adj[h]&bit(e.y)) q=next[e.y];
                if(q<0){
                    assert(popcount(e.labels)==2);
                    q=(next[e.x]+1)%4;
                }
                pos[h]=((q+1)%4)*ng+rank;
                for(Mask b=homes[h];b;b&=b-1){
                    Mask t=bases[low(b)]&~bit(h);
                    int x=low(t), y=low(t&(t-1));
                    if(pos[x]<0 && pos[y]<0){
                        assert(r[x]==1&&r[y]==1);
                        pos[x]=q*ng+rank;
                    }
                    if(pos[x]<0)pos[x]=(pos[y]+2*ng)%(4*ng);
                    if(pos[y]<0)pos[y]=(pos[x]+2*ng)%(4*ng);
                    assert(abs(pos[x]-pos[y])==2*ng);
                }
            }
        }
        for(int i=0;i<N;++i)assert(pos[i]>=0);
        if(!signs.start(root.adj,N,ng,H))return;
        ++roots;
        State c=root;
        Row s=c.open;
        while(!s.empty()){
            int k=s.take();
            auto [x,y]=edges[k];
            if(signs.p.d[0][x]&bit(y))c.open.drop(k);
        }
        solve(c,0);
    }
    // A triple missing quadrant a moves to missing a+1 at the
    // next crossing in that triple. Simultaneous moves are allowed.
    void visit(Mask left,int used){
        if(!left){output();return;}
        for(Mask m=used?left:1;m;m&=m-1){
            int u=low(m);
            if(prev[u]>=0 && left&bit(prev[u]))continue;
            Group& e=g[u];
            if(e.x<0){
                e.slot=used;
                for(int q=0;q<2;++q){
                    e.phase=q;
                    visit(left^bit(u),used+1);
                }
                continue;
            }
            int i=e.i,j=e.j,a=miss[i],b=j<0?-1:miss[j];
            if(j>=0 && !(e.rel&bit((a-b+4)%4)))continue;
            int c=(a+1)%4,d=(b+1)%4;
            --freq[a]; ++freq[c]; miss[i]=c;
            if(j>=0){--freq[b]; ++freq[d]; miss[j]=d;}
            if(freq[a] && (j<0||freq[b])){
                e.slot=used;
                next[e.x]=c;
                if(j>=0)next[e.y]=d;
                visit(left^bit(u),used+1);
            }
            if(j>=0){++freq[b]; --freq[d]; miss[j]=b;}
            ++freq[a]; --freq[c];miss[i]=a;
        }
    }
    // rel is the bit mask for possible quadrant differences.
    // 1 = double, 4 = opposite, 5 = either, 10 = adjacent.
    void run(const State& h){
        root=h;
        Mask anchors=0;
        for(int j=0;j<6;++j)anchors|=bases[j];
        while(anchors){
            Group& e=g[ng++];
            int x=low(anchors);
            Mask labels=h.adj[x]&H;
            Mask t=bit(x);
            if(labels){
                int k=low(labels);
                e.labels=labels|(h.adj[k]&H);
                for(Mask s=e.labels;s;s&=s-1)t|=h.adj[low(s)]&anchors;
            }
            anchors&=~t;
            for(Mask s=t;s;s&=s-1)
                for(Mask z=homes[low(s)]&63;z;z&=z-1){
                    if(e.x<0){e.x=low(s);e.i=low(z);}
                    else {assert(e.y<0);e.y=low(s);e.j=low(z);}
                }
            if(e.y>=0){
                assert(e.i!=e.j);
                if(e.x==e.y)e.rel=1;
                else if(!(labels&h.adj[e.y]))e.rel=10;
                else e.rel=(homes[e.x]&homes[e.y])?4:5;
            }
        }
        int j=0;
        Mask unused=H;
        for(int i=0;i<ng;++i)unused&=~g[i].labels;
        if(unused){
            assert(popcount(unused)==2);
            assert(h.adj[low(unused)]&unused);
            g[ng++].labels=unused;
        }
        while(j<ng && g[j].rel!=1)++j;
        if(j>=ng){
            j=0;
            while(j<ng && !(g[j].rel&5))++j;
        }
        assert(j<ng);
        swap(g[0],g[j]);
        fill(prev,prev+ng,-1);
        for(int u=0;u<ng;++u)if(!g[u].labels&&g[u].y<0)
            for(int v=0;v<u;++v)if(!g[v].labels&&g[v].y<0&&g[v].i==g[u].i)
                 prev[u]=v;
        int a[4]={0,1,2,3};
        for(int b:{0,2})if(g[0].rel & bit(b))do {
            int k=0;
            fill(freq,freq+4,0);
            for(int u=0;u<6;++u){
                miss[u]=u==g[0].i?0:u==g[0].j?b:a[k++];
                ++freq[miss[u]];
            }
            visit(bit(ng)-1,0);
        }while(next_permutation(a,a+4));
    }
};
