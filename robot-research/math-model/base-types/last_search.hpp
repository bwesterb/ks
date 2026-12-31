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
        if(i==3)continue;
        Set mixed;
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)
            if(!(side[i]&(bit(x)|bit(y))) && !(same_sign[i][x]&bit(y)))
                mixed.add(index_of(i,x,y));
        rows.push_back(mixed&root.free);
    }
}

// Merge all classes known to require the unique paired group.
bool combine(const Pattern& p,State& h){
    for(int i=1;i<=2;i++){
        int y=-1;
        for(Mask rem=bit(n)-1;rem;){
            int x=countr_zero(rem);
            Mask c=h.same[i][x];
            rem&=~c;
            if(c&side[i])continue;
            if((c&fixed_pair[i]) || (c&~same_sign[i][x]) || popcount(c)>4-sides[i]){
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
    for(int i=1;i<=2;i++){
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

void read_representatives(){
    cin>>mode>>marked>>first>>second;
    assert(cin && 1<=mode && mode<=3);
}

void search(const Pattern& p, State state);
void run_representatives(const Pattern& p,State root){
    int e=index_of(mode,first,second);
    if(!root.free.has(e)||!root.allowed(p,e)||!root.select(p,e))return;
    if(combine(p,root))search(p,root);
}
