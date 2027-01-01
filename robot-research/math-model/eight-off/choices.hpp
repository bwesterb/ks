// Find an independent selection with as few pairs available as possible.
// Stop at an empty row. A cheaper row only improves the branching.
struct Choice {
    RaySet possible[30]{},blocked[30]{};
    RaySet p=0;
    int least=MAXE+1;
    Row row;
    void search(RaySet left,RaySet chosen,RaySet banned,RaySet costly,int cost) {
        if(cost>=least)return;
        if(!left){least=cost;p=chosen;return;}
        RaySet options=0;
        int count=4;
        RaySet ban=banned|((cost+1==least)?costly:0);
        for(RaySet s=left;s;s&=s-1){
            auto a=bases[countr_zero(s)]&~ban;
            int k=popcount(a);
            if(k<count){
                if(!k)return;
                count=k;options=a;
            }
        }
        for(int pass=0;pass<2;pass++){
            for(RaySet u=options&(pass?costly:~costly);u;u&=u-1){
                int v=countr_zero(u);
                search(left&~homes[v],chosen|rbit(v),banned|blocked[v],costly|possible[v],
                       cost+popcount(chosen&possible[v]));
                if(cost+pass>=least)return;
            }
        }
    }
    bool find(State& h,int depth){
        for(int i=0;i<N;i++)blocked[i]=h.adj[i];
        Row open=h.open;
        while(!open.empty()){
            int i=open.take();
            auto [x,y]=edges[i];
            if(depth && !h.ok(edges[i])){h.open.drop(i);continue;}
            possible[x]|=rbit(y);possible[y]|=rbit(x);
        }
        int a=-1;
        for(int i=0;i<N;i++)if(h.m[i]<need[i]){
            int k=popcount(possible[i])-(need[i]-h.m[i])+1;
            if(k<=0)return false;
            if(k<least){least=k;a=i;}
        }
        search(rbit(NT)-1,0,0,0,0);
        if(least==0)return false;
        if(p){
            for(RaySet b=p;b;b&=b-1){
                int i=countr_zero(b);
                for(RaySet r=possible[i]&(b-1)&b;r;r&=r-1)row.add(idx[i][countr_zero(r)]);
            }
        }else if(a>=0){
            RaySet r=possible[a];
            for(int i=h.m[a]+1;i<need[a];i++)r&=r-1;
            for(;r;r&=r-1)row.add(idx[a][countr_zero(r)]);
        }
        assert(least==MAXE+1||row.size()==least);
        return true;
    }
};
void solve(State h,int depth){
    ++nodes;
    if(nodes%5000000==0)cerr<<"progress "<<records<<" nodes "<<nodes<<" intervals "<<terminals<<endl;
    Choice q;
    if(!q.find(h,depth))return;
    if(q.row.empty()){
        terminals++;
        static cosine::Test ct;
        if(ct.refuted(N,h.adj,32))return;
        leaves++;
        cout<<"unresolved "<<records;
        for(int x=0;x<N;x++)cout<<" "<<h.adj[x];
        cout<<endl;
        return;
    }
    ++n_rows;
    while(!q.row.empty()){
        int e=q.row.take();
        State c=h;
        if(c.take(e))solve(c,depth+1);
        h.open.drop(e);
    }
}
