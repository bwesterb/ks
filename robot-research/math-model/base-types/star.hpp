// 056f. The seven residual bases are disjoint. A side endpoint is
// an interior belonging to a side edge of the indicated plane.
Mask side[4], same_sign[4][Limit];
int owner[Limit], sides[4];
bool fits[4][1<<Limit];

void star_init(const Pattern& p) {
    int count=0;
    Mask octant[4]{};
    for(int x=0;x<n;x++){
        owner[x]=-1;
        octant[p.colour[x]]|=bit(x);
    }
    auto assign=[&](Mask a){
        for(Mask b=a;b;b&=b-1){
            int x=countr_zero(b);
            assert(owner[x]==-1);
            owner[x]=count;
        }
        ++count;
    };
    for(Mask a:p.triples)assign(a);
    for(int i=1;i<=3;i++){
        side[i]=0;
        sides[i]=p.edges[i].size();
        assert(sides[i]==1 || sides[i]==2);
        for(Mask a:p.edges[i]){
            assign(a);
            side[i]|=a;
        }
        for(int x=0;x<n;x++)same_sign[i][x]=p.positive(x,i)
            ? (octant[0]|octant[i]) : ~(octant[0]|octant[i]);

        // Bounds from 051l on any group outside the side endpoints.
        // Each member contributes one occurrence in an untouched base.
        int u=7-sides[i];
        for(Mask a=0;a<bit(n);a++){
            bool ok=popcount(a)<=u;
            int maximum=0;
            for(int c=0;c<4;c++){
                int w=popcount(octant[c]&a);
                if(w>u-3)ok=false;
                maximum+=(w==u-3);
            }
            fits[i][a]=ok && maximum<=1;
        }
    }
    assert(count==7);
    for(int x=0;x<n;x++)assert(owner[x]>=0);
}

struct Slots {
    Mask spent[7]{}, paired[4]{};
    bool available(int a,int b)const{
        return a!=b && !(spent[a]&bit(b));
    }
    bool record(int a,int b){
        if(!available(a,b))return false;
        spent[a]|=bit(b);
        spent[b]|=bit(a);
        return true;
    }

    bool possible(int i,int x,int y,const Matrix& adj,const Matrix (&eq)[4])const{
        if(!i){
            if(!available(owner[x],owner[y]))return false;
            // Do not create two common neighbours of parallel projections.
            for(int j=1;j<=3;j++){
                if(adj[x]&eq[j][y]&same_sign[j][y])return false;
                if(adj[y]&eq[j][x]&same_sign[j][x])return false;
            }
            return true;
        }

        Mask u=eq[i][x], v=eq[i][y];
        Mask su=u&side[i], sv=v&side[i];
        if(!su && !sv)return fits[i][u|v];
        // An unpaired normal has one side edge and one sign.
        if(su && sv)return false;
        if(!su){swap(u,v);swap(su,sv);}
        int z=countr_zero(su);
        if(((u|v)&~same_sign[i][z]) || popcount(u|v)>5-sides[i])return false;
        for(Mask w=v;w;w&=w-1)
            if(!available(owner[z],owner[countr_zero(w)]))return false;
        return true;
    }

    bool record_merge(int i,Mask group,const Matrix& eq){
        if(!(group&side[i]))return true;
        int z=countr_zero(group&side[i]);
        for(Mask w=group&~eq[z];w;w&=w-1)
            if(!record(owner[z],owner[countr_zero(w)]))return false;
        return true;
    }
};
