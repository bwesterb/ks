void read_representatives(){
    cin>>mode>>first>>second>>min_y>>min_private>>min_mate>>gaps;
    assert(cin && gaps>=0);
}

bool start_search(const Pattern& p,State& h){
    if(!h.score.prepare(p))return false;
    if(mode){
        int f=index_of(mode,first,second);
        if(!h.free.has(f) || !h.select(p,f))return false;
    }
    for(int i=1;i<=2;i++)
        for(Mask w=(bit(n)-1)&~side[i];w;w&=w-1){
            int x=countr_zero(w);
            int f=wing_hit(i,x);
            lookup[f]={i,x,n};
            h.free.add(f);
        }
    return true;
}

bool possible_here(const Pattern& p,const State& h,int e){
    auto [i,x,y]=lookup[e];
    if(!h.score.ok(both_ends[e]))return false;
    if(y!=n)return h.allowed(p,e);
    if(h.same[i][x]!=bit(x))return false;
    if(!fits[i][h.paired[i]|bit(x)])return false;
    for(Mask w=h.paired[i];w;w&=w-1){
        int f=index_of(i,x,countr_zero(w));
        if(!h.free.has(f) || !h.allowed(p,f))return false;
    }
    return true;
}

bool place(const Pattern& p,State& h,int e){
    auto [i,x,y]=lookup[e];
    h.score.add(both_ends[e]);
    if(y!=n)return h.select(p,e);
    if(h.paired[i]){
        int f=index_of(i,x,countr_zero(h.paired[i]));
        if(!h.select(p,f))return false;
    }
    h.paired[i]|=bit(x);
    h.used.add(e);
    h.free.drop(e);
    return true;
}

// Require one or two of the available contacts at a ray.
void at_least(Set r,int need){
    if(need<=0)return;
    if(r.size()<need){rows.push_back(Set{});return;}
    if(need==1){rows.push_back(r);return;}
    Set q=r;
    while(!q.empty()){
        int e=q.take();
        Set a=r;
        a.drop(e);
        rows.push_back(a);
    }
}

void bound(const Pattern& p,const State& root){
    Set slots[27], contacts[8][10];
    for(int e=0;e<4*Bits;e++)if(root.free.has(e)){
        auto [i,x,y]=lookup[e];
        if(i && y!=n){
            // One representative per unpaired normal.
            if(!(side[i]&(bit(x)|bit(y))))continue;
            int a=(side[i]&bit(x))?x:y;
            if((side[i]&bit(x)) && (side[i]&bit(y)))continue;
            Mask d=root.same[i][a]&side[i];
            if(countr_zero(d)!=a)continue;
        }
        if(!possible_here(p,root,e))continue;
        auto [j,k]=both_ends[e];
        slots[j].add(e);
        slots[k].add(e);
        for(int l=0;l<2;l++){
            for(Mask a=bases[j]&intersect;a;a&=a-1)
                for(Mask b=bases[k]&~intersect;b;b&=b-1)
                    contacts[countr_zero(a)][countr_zero(b)].add(e);
            swap(j,k);
        }
    }
    for(int x=0;x<27;x++)at_least(slots[x],minimum[x]-root.score.m[x]);
    if(gaps>1)return;
    for(Mask a=intersect;a;a&=a-1){
        int j=countr_zero(a);
        // Ignore contacts already supplied by either shared axis.
        Mask skip=0;
        for(int c=27;c<=28;c++)
            for(unsigned r=root.score.extra[c];r;r&=r-1)
                if(bases[countr_zero(r)]&bit(j))skip|=bases[c];
        for(Mask b=(bit(10)-1)&~(intersect|skip);b;b&=b-1){
            auto& v=contacts[j][countr_zero(b)];
            if(gaps==0)rows.push_back(v);
            else for(Mask c=b&(b-1);c;c&=c-1){
                auto& w=contacts[j][countr_zero(c)];
                Set q;
                for(int l=0;l<4;l++)q.w[l]=v.w[l]|w.w[l];
                rows.push_back(q);
            }
        }
    }
}

// For every independent choice of interiors hitting the interior
// triples, try a compatible axis and all possible private wing rays.
void demand(const Pattern& p,const State& root){
    bound(p,root);
    for(Mask s:p.sets){
        Set blockers,pair[3][2];
        Mask must=0;
        bool discard=false;
        for(int i=1;i<=3;i++){
            int miss=0;
            for(Mask e:p.edges[i])if(!(e&s)){
                if(e&joint[i])miss++;
                must|=bit(i);
                int y=countr_zero(e);
                for(Mask w=s&same_sign[i][y];w;w&=w-1)
                    blockers.add(index_of(i,y,countr_zero(w)));
            }
            if(miss==1)discard=true;
            if(i<=2)for(Mask w=s&~side[i];w;w&=w-1){
                int x=countr_zero(w);
                pair[i][p.positive(x,i)].add(wing_hit(i,x));
            }
        }
        if(discard || must==14)continue;
        for(Mask u=s;u;u&=u-1)for(Mask v=u&(u-1);v;v&=v-1)
            blockers.add(index_of(0,countr_zero(u),countr_zero(v)));
        if(!(blockers&root.used).empty())continue;
        blockers=blockers&root.free;
        for(int i=1;i<=3;i++)if(!(must&bit(i))){
            for(int a=0;a<1+(i!=1);a++)for(int b=0;b<1+(i!=2);b++){
                Set r=blockers;
                if(i!=1)r.w[1]|=pair[1][a].w[1];
                if(i!=2)r.w[2]|=pair[2][b].w[2];
                rows.push_back(r);
            }
        }
    }
}
