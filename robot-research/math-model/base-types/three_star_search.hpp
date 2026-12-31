void contact_rows(const Pattern& p,const State& root){
    vector<Set> optional;
    for(int i=1;i<=3;i++){
        for(Mask e:p.edges[i]){
            int x=countr_zero(e);
            Set r;
            for(Mask w=(bit(n)-1)&~hall[i]&same_sign[i][x];w;w&=w-1)
                r.add(index_of(i,x,countr_zero(w)));
            if(i==1 && !cc)optional.push_back(r&root.free);
            else rows.push_back(r&root.free);
        }
    }
    for(int a=0;a<int(optional.size());a++)for(int b=0;b<a;b++){
        Set u=optional[a];
        for(int i=1;i<=3;i++)u.w[i]|=optional[b].w[i];
        rows.push_back(u);
    }
    Set mixed;
    for(int x=0;x<n;x++)for(int y=0;y<x;y++)
        if(!(hall[1]&(bit(x)|bit(y))) && !(same_sign[1][x]&bit(y)))
            mixed.add(index_of(1,x,y));
    rows.push_back(mixed&root.free);
}

bool combine(const Pattern& p,State& h){
    int y=-1;
    for(Mask rem=bit(n)-1;rem;){
        int x=countr_zero(rem);
        Mask c=h.same[1][x];
        rem&=~c;
        if(c&hall[1])continue;
        if((c&~same_sign[1][x]) || weight(c)>5-sides[1] ||
             (sides[1]==4 && (c&centres))){
            if(y>=0){
                int f=index_of(1,x,y);
                if(!h.free.has(f)||!h.allowed(p,f)||!h.select(p,f))return false;
            }
            y=x;
        }
    }
    if(y>=0){
        Mask group=h.same[1][y];
        for(Mask w=group&~h.paired[1];w;w&=w-1)
            if(!h.record(bit(9),owner[countr_zero(w)]))return false;
        h.paired[1]=group;
    }
    return true;
}

void reachable(const Pattern& p,const State& h,Mask (&can)[4]){
    Mask g=h.paired[1];
    can[1]=g;
    for(Mask rem=(bit(n)-1)&~(g|hall[1]);rem;){
        int x=countr_zero(rem);
        Mask c=h.same[1][x];
        rem&=~c;
        if((c&hall[1]) || !fits(g|c))continue;
        bool ok=true;
        for(Mask a=c;a&&ok;a&=a-1){
            int z=countr_zero(a);
            if(!h.available(bit(9),owner[z])){ok=false;break;}
            for(Mask b=g;b;b&=b-1){
                int f=index_of(1,z,countr_zero(b));
                if(!h.free.has(f)||!h.allowed(p,f)){ok=false;break;}
            }
        }
        if(ok)can[1]|=c;
    }
}

bool possible_here(const Pattern& p,const State& h,const Mask (&can)[4],int e){
    auto [i,x,y]=lookup[e];
    if(i && !(same_sign[i][x]&bit(y)) && ((bit(x)|bit(y))&~can[i]))return false;
    return h.allowed(p,e);
}

void read_representatives(){
    for(auto& a:home)cin>>a;
    assert(cin);
}

void search(const Pattern& p, State state);
void run_representatives(const Pattern& p,State root){
    for(int j:{0,2})if(!(home[j]&centres)){
        int x=countr_zero(home[j]), y=countr_zero(home[j+1]);
        int i=p.colour[x]^p.colour[countr_zero(home[j]&(home[j]-1))];
        int e=index_of(i,x,y);
        if(!root.free.has(e)||!root.allowed(p,e)||!root.select(p,e))return;
    }
    if(combine(p,root))search(p,root);
}
