// Every unpaired normal must hit some interior of a different base.
// Both members of the unique pair must hit at least one interior.
void contact_rows(const Pattern& p,const State& root){
    for(int i=1;i<=3;i++){
        for(Mask e:p.edges[i]){
            if(e==fixed_pair[i])continue;
            int x=countr_zero(e);
            Set r;
            for(Mask w=(bit(n)-1)&~side[i]&same_sign[i][x];w;w&=w-1)
                r.add(index_of(i,x,countr_zero(w)));
            rows.push_back(r&root.free);
        }
        if(sides[i]==2 && repeated){
            if(side[i]&repeated){
                // The repeated occurrence already uses the only
                // unpaired hit, leaving no extra interior neighbour.
                rows.push_back(Set{});
            }else{
                // The paired class of the double occurrence meets
                // all five untouched bases.
                int d=countr_zero(repeated);
                for(int b=0;b<7;b++)if(!(owner[d]&bit(b))){
                    bool eligible=true;
                    Set hit;
                    for(int x=0;x<n;x++)if(owner[x]&bit(b)){
                        if(side[i]&bit(x))eligible=false;
                        if(p.colour[x]!=p.colour[d])hit.add(index_of(i,x,d));
                    }
                    if(eligible)rows.push_back(hit&root.free);
                }
            }
        }
        Set mixed;
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)
            if(!(side[i]&(bit(x)|bit(y))) && !(same_sign[i][x]&bit(y)))
                mixed.add(index_of(i,x,y));
        rows.push_back(mixed&root.free);
    }
}

// Merge all classes known to require the unique paired group.
bool combine(const Pattern& p,State& h){
    for(int i=1;i<=3;i++){
        int y=-1;
        for(Mask rem=bit(n)-1;rem;){
            int x=countr_zero(rem);
            Mask c=h.same[i][x];
            rem&=~c;
            if(c&side[i])continue;
            if((c&fixed_pair[i]) || (c&~same_sign[i][x]) || weight(c)>3-sides[i]){
                if(y>=0){
                    int f=index_of(i,x,y);
                    if(!h.free.has(f)||!h.allowed(p,f)||!h.select(p,f))return false;
                }
                y=x;
                h.paired[i]=h.same[i][x];
            }
        }
    }
    return true;
}

// Any new mixed-sign relation must join the paired group. Compute
// potential members once at the node, before testing individual rows.
void reachable(const Pattern& p,const State& h,Mask (&can)[4]){
    for(int i=1;i<=3;i++){
        Mask g=h.paired[i];
        can[i]=g;
        for(Mask rem=(bit(n)-1)&~(g|side[i]);rem;){
            int x=countr_zero(rem);
            Mask c=h.same[i][x];
            rem&=~c;
            if((c&side[i]) || !fits[i][g|c])continue;
            bool ok=true;
            for(Mask a=c;a&&ok;a&=a-1)for(Mask b=g;b;b&=b-1){
                int f=index_of(i,countr_zero(a),countr_zero(b));
                if(!h.free.has(f)||!h.allowed(p,f)){ok=false;break;}
            }
            if(ok)can[i]|=c;
        }
    }
}

bool possible_here(const Pattern& p,const State& h,const Mask (&can)[4],int e){
    auto [i,x,y]=lookup[e];
    if(i && !(same_sign[i][x]&bit(y)) && ((bit(x)|bit(y))&~can[i]))return false;
    return h.allowed(p,e);
}

struct Witness {
    int selected[3];
    Mask forbidden[3];
};
vector<Witness> representatives;
void read_representatives(){
    int k;
    cin>>mode>>marked>>k;
    assert(0<=mode && mode<=2 && 0<=marked && marked<n);
    assert(cin && (n==18-int(mode==INTERIOR) ? k>0 : k==0));
    representatives.resize(k);
    for(auto& row:representatives){
        for(int& x:row.selected)cin>>x;
        for(Mask& m:row.forbidden)cin>>m;
    }
    assert(cin);
}

bool impose(const Pattern& p,State& state,const Witness& r){
    for(int i=1;i<=3;i++){
        assert(p.edges[i].size()==1);
        if(fixed_pair[i])continue;
        int a=countr_zero(p.edges[i][0]);
        for(Mask w=r.forbidden[i-1];w;w&=w-1)
            state.free.drop(index_of(i,a,countr_zero(w)));
        int f=index_of(i,a,r.selected[i-1]);
        if(!state.free.has(f) || !state.allowed(p,f) || !state.select(p,f))return false;
    }
    return true;
}

void search(const Pattern& p, State state);
void run_representatives(const Pattern& p,State root){
    for(int i=1;i<=3;i++)if(joint[i]){
        int e=index_of(i,countr_zero(p.edges[i][0]),countr_zero(p.edges[i][1]));
        if(!root.free.has(e)||!root.allowed(p,e)||!root.select(p,e))return;
    }
    if(!combine(p,root))return;
    if(representatives.empty())search(p,root);
    for(const auto& r:representatives){
        State state=root;
        if(impose(p,state,r))search(p,state);
    }
}
