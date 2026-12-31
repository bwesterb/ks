// For a mixed relation in plane 2, each end must join the
// marked group. Keep two rows of necessary conditions, projecting
// onto one sign at a time. Use one literal per initial class pair.
void project(const Pattern& p,const State& root){
    vector<Set> next;
    for(Set r:rows){
        Set demand[2]={r,r};
        bool valid[2]={true,true};
        for(int i=1;i<=3;i++){
            Set l;
            l.w[i]=r.w[i];
            demand[0].w[i]=demand[1].w[i]=0;
            while(!l.empty()){
                int e=l.take();
                auto [j,x,y]=lookup[e];
                x=countr_zero(root.same[i][x]);
                y=countr_zero(root.same[i][y]);
                if(i==2 && !(same_sign[i][x]&bit(y))){
                    for(int h:{x,y}){
                        int d=p.positive(h,i);
                        if(fixed_pair[i]&bit(h)){
                            valid[d]=false;
                        }else{
                            int f=index_of(i,marked,h);
                            if(root.free.has(f))demand[d].add(f);
                        }
                    }
                }else{
                    int f=index_of(i,x,y);
                    if(root.free.has(f)){
                        demand[0].add(f);
                        demand[1].add(f);
                    }
                }
            }
        }
        if(valid[0])next.push_back(demand[0]);
        if(valid[1] && (!valid[0] || !demand[0].subset(demand[1])))next.push_back(demand[1]);
    }
    swap(rows,next);
}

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
        if(i==2){
            for(Mask f:{same_sign[i][marked],~same_sign[i][marked]}){
                Set r;
                for(Mask w=(bit(n)-1)&~(side[i]|fixed_pair[i])&f;w;w&=w-1)
                    r.add(index_of(i,marked,countr_zero(w)));
                rows.push_back(r&root.free);
            }
            continue;
        }
        Set mixed;
        for(int x=0;x<n;x++)for(int y=0;y<x;y++)
            if(!(side[i]&(bit(x)|bit(y))) && !(same_sign[i][x]&bit(y)))
                mixed.add(index_of(i,x,y));
        rows.push_back(mixed&root.free);
    }
    project(p,root);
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
    cin>>marked;
    assert(cin);
}
void search(const Pattern& p, State state);
void run_representatives(const Pattern& p,State root){
    if(combine(p,root))search(p,root);
}
