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
    }
}
// A mixed-sign relation among free interiors fixes both
// projections to the paired group of that plane.
bool combine(const Pattern& p,State& h){
    for(int i=1;i<=2;i++)
        for(Mask rem=bit(n)-1;rem;){
            int x=countr_zero(rem);
            Mask c=h.same[i][x];
            rem&=~c;
            if(c&(side[i]|fixed_pair[i]))continue;
            if(c&~same_sign[i][x]){
                int f=index_of(i,x,marked[i]);
                if(!h.free.has(f)||!h.allowed(p,f)||!h.select(p,f))return false;
            }
        }
    return true;
}
void reachable(const Pattern& p,const State& h,Mask (&can)[4]){
    for(int i=1;i<=2;i++){
        Mask g=h.same[i][marked[i]];
        can[i]=g;
        for(Mask rem=(bit(n)-1)&~(g|side[i]);rem;rem&=rem-1){
            int x=countr_zero(rem);
            int f=index_of(i,marked[i],x);
            if(h.free.has(f)&&h.allowed(p,f))can[i]|=bit(x);
        }
    }
}
bool possible_here(const Pattern& p,const State& h,const Mask (&can)[4],int e){
    auto [i,x,y]=lookup[e];
    if(i && !(same_sign[i][x]&bit(y)) && ((bit(x)|bit(y))&~can[i]))return false;
    return h.allowed(p,e);
}

void read_representatives(){
    cin>>marked[1]>>marked[2];
    assert(cin);
}
void search(const Pattern& p, State state);
// Seed the required hits of p1, q1, p2, q2 in that order.
// A dropped edge cannot be used later, so each actual system
// follows its first available contact at every step.
void seed(const Pattern& p,State h,int k){
    if(k==8){search(p,h);return;}
    if(sides[1]==3 && sides[2]==3 && (k==1 || k==5)){
        seed(p,h,k+1);
        return;
    }
    int i=k/4+1;
    Mask rem=(bit(n)-1)&~(side[i]|fixed_pair[i]);
    rem&=(k&2)?~pos[i]:pos[i];
    for(;rem;rem&=rem-1){
        int x=countr_zero(rem);
        int e=index_of(i,x,marked[i]);
        if(!h.free.has(e)||!h.allowed(p,e))continue;
        State child=h;
        if(child.select(p,e))seed(p,child,k+1);
        h.free.drop(e);
    }
}
void run_representatives(const Pattern& p,State root){
    seed(p,root,0);
}
