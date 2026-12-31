// 057zk. Generate a short transversal clause at each node, avoiding
// a potentially large initial list of transversals through the stars.
struct Plan{
    RaySet block[30]{},maybe[30]{};
    RaySet answer=0;
    int score=1000;
    // A transversal surviving even all currently possible pairs at
    // once certifies colourability of every extension of this node.
    bool safe(RaySet left,RaySet ban)const{
        if(!left)return true;
        RaySet choices=0;
        int n=4;
        for(RaySet t=left;t;t&=t-1){
            auto u=bases[countr_zero(t)]&~ban;
            int k=popcount(u);
            if(!k)return false;
            if(k<n){choices=u;n=k;}
        }
        for(RaySet t=choices;t;t&=t-1){
            int x=countr_zero(t);
            if(safe(left&~homes[x],ban|block[x]|maybe[x]))return true;
        }
        return false;
    }
    // Count possible blocking pairs inside a proposed transversal.
    // The mask paid marks all neighbours of the chosen rays along
    // possible edges. Avoid that mask when the budget is exhausted.
    void cheap(RaySet left,RaySet picked,RaySet banned,RaySet paid,int cost){
        if(cost>=score)return;
        if(!left){answer=picked;score=cost;return;}
        RaySet choices=0;
        int n=4;
        RaySet exclude=banned|(cost+1==score?paid:0);
        for(RaySet t=left;t;t&=t-1){
            auto u=bases[countr_zero(t)]&~exclude;
            int k=popcount(u);
            if(!k)return;
            if(k<n){choices=u;n=k;}
        }
        for(RaySet t=choices;t;t&=t-1){
            int x=countr_zero(t);
            cheap(left&~homes[x],picked|rbit(x),banned|block[x],paid|maybe[x],
                  cost+popcount(maybe[x]&picked));
            if(score<=1 || cost>=score)return;
        }
    }
    void fill(State& h){
        for(int x=0;x<N;x++)block[x]=h.adj[x];
        Row e=h.open;
        while(!e.empty()){
            int j=e.take();
            auto [x,y]=edges[j];
            if(!h.ok(edges[j])){
                h.open.drop(j);
                continue;
            }
            maybe[x]|=rbit(y);
            maybe[y]|=rbit(x);
        }
    }
};
void solve(State h,int depth){
    nodes++;
    if(nodes%1000000==0)cerr<<"graphs "<<records<<" nodes "<<nodes<<" leaves "<<leaves<<'\n';
    Plan p;
    p.fill(h);
    int target=-1,degree=1000;
    for(int x=0;x<N;x++)if(need[x]>h.m[x] ||
        (r[x]==1 && h.m[x]==1 && (h.adj[countr_zero(h.added[x])]&high))){
        int c=popcount(p.maybe[x]);
        if(!c)return;
        if(c<degree){degree=c;target=x;}
    }
    RaySet all=rbit(NT)-1;
    if(p.safe(all,0))return;
    // Prefer a clause shorter than the best degree obligation,
    // trying lengths one through three before a full search.
    if(degree>1){
        p.score=min(4,degree);
        p.cheap(all,0,0,0,0);
        if(!p.answer && target<0){
            p.score=1000;
            p.cheap(all,0,0,0,0);
        }
    }
    Row best;
    if(p.answer){
        for(RaySet t=p.answer;t;t&=t-1){
            int x=countr_zero(t);
            for(RaySet a=p.maybe[x]&(t&(t-1));a;a&=a-1)
                best.add(idx[x][countr_zero(a)]);
        }
        assert(best.size()==p.score);
    }else if(target>=0){
        for(RaySet t=p.maybe[target];t;t&=t-1)best.add(idx[target][countr_zero(t)]);
    }else{
        terminals++;
        cosine::Test ct;
        if(ct.refuted(N,h.adj,32))return;
        leaves++;
        cout<<"unresolved "<<records;
        for(int x=0;x<N;x++)cout<<" "<<h.adj[x];
        cout<<endl;
        return;
    }
    while(!best.empty()){
        int j=best.take();
        State c=h;
        if(c.take(j))solve(c,depth+1);
        h.open.drop(j);
    }
}
