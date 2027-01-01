// Store, for each edge, the rows containing it.
using Wide=Mask __attribute__((vector_size(64)));
vector<Wide> contains[MAXE],live[MAXE+2];
int groups;
void index_rows(){
    groups=(rows.size()+511)/512;
    live[0].assign(groups,Wide{});
    for(int e=0;e<count_edges;e++)contains[e].assign(groups,Wide{});
    int j=0;
    for(auto q:rows){
        int g=j/512, w=j/64%8, t=j%64;
        live[0][g][w]|=bit(t);
        while(!q.empty()){int e=q.take();contains[e][g][w]|=bit(t);}
        ++j;
    }
}
void solve(State h,int depth,int incoming=-1){
    nodes++;
    if(nodes%1000000==0)cerr<<"graphs "<<records<<" nodes "<<nodes<<" leaves "<<leaves<<'\n';
    Row best;
    auto& next=active_rows[depth+1];

    int minimum=MAXE+1,bestScore=-1024;
    auto priority=[&](int e){
        return (conflict[e]&h.open).size()-frequency[e];
    };
    next.clear();
    auto filter=[&](Row choices){
        int n=choices.size();
        if(!n)return false;

        if(n<minimum){minimum=n;best=choices;bestScore=-1024;}
        if(n==minimum && n<=6 && n>1){
            auto d=choices;
            int score=0,lo=MAXE;
            while(!d.empty()){
                int v=priority(d.take());
                lo=min(lo,v);score+=v;
            }
            score+=2*lo;
            if(score>bestScore){bestScore=score;best=choices;}
        }
        // No edge conflicting with every option can be present.
        if(n<=3){
            Row common=conflict[choices.take()];
            while(!choices.empty())common=common&conflict[choices.take()];
            for(int i=0;i<W;i++)h.open.w[i]&=~common.w[i];
        }
        return true;
    };
    Row pool=h.open;
    while(!pool.empty()){
        int i=pool.take();
        if(!h.ok(edges[i]))h.open.drop(i);
    }

    auto &here=live[depth],&later=live[depth+1];
    later.resize(groups);
    int pool_id[MAXE],pool_n=0;
    for(Row q=h.open;!q.empty();)pool_id[pool_n++]=q.take();
    for(int j=0;j<groups;j++){
        Wide l=here[j];
        if(incoming>=0)l&=~contains[incoming][j];
        later[j]=l;
        Wide a{},b{},c{},d{};
        for(int i=0;i<pool_n;i++){
            Wide q=contains[pool_id[i]][j];
            d|=q&c;c|=q&b;b|=q&a;a|=q;
        }
        Wide bad=l&~a;
        Mask fail=0;
        for(int w=0;w<8;w++)fail|=bad[w];
        if(fail)return;
        Wide shortrow=l&~d;
        for(int w=0;w<8;w++)for(Mask m=shortrow[w];m;m&=m-1){
            auto& row=rows[512*j+64*w+countr_zero(m)];
            if(!filter(row&h.open))return;
        }
    }
    if(minimum>3)for(int j=0;j<groups;j++){
        auto &l=later[j];
        for(int w=0;w<8;w++)for(Mask m=l[w];m;m&=m-1){
            auto& row=rows[512*j+64*w+countr_zero(m)];
            if(!filter(row&h.open))return;
        }
    }
    if(best.empty()){
        terminals++;if(!h.logs.ok())return;
        leaves++;
        cout<<"unresolved "<<records;
        for(int x=0;x<N;x++)cout<<" "<<h.adj[x];
        cout<<endl;
        return;
    }
    best=best&h.open;
    while(!best.empty()){

        auto q=best;int e=q.take();
        int highest=priority(e);
        while(!q.empty()){
            int f=q.take(),v=priority(f);
            if(v>highest){highest=v;e=f;}
        }
        best.drop(e);
        State c=h;
        if(c.take(e))solve(c,depth+1,e);
        h.open.drop(e);
    }
}
