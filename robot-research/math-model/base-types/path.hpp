// 056h. Slots 0..7 represent residual bases. The wings have bits 8, 9.
// side[i] stores only endpoints of unpaired side normals.
int marked[4];
Mask side[4], same_sign[4][Limit], owner[Limit], fixed_pair[4], pos[4];
int sides[4];
bool fits[4][1<<Limit];

void star_init(const Pattern& p) {
    int count=0;
    Mask octant[4]{};
    for(int x=0;x<n;x++){
        owner[x]=0;
        octant[p.colour[x]]|=bit(x);
    }
    auto assign=[&](Mask a){
        for(Mask b=a;b;b&=b-1){
            int x=countr_zero(b);
            assert(!owner[x]);
            owner[x]=bit(count);
        }
        ++count;
    };
    for(Mask a:p.triples)assign(a);
    for(int i=1;i<=3;i++){
        side[i]=fixed_pair[i]=0;
        sides[i]=p.edges[i].size();
        assert(sides[i]>=2 && sides[i]<=3);
        for(Mask a:p.edges[i]){
            if(i<3 && (a&bit(marked[i])))fixed_pair[i]=a;
            else side[i]|=a;
            assign(a);
        }
        assert((i<3)==(fixed_pair[i]!=0));
        for(int x=0;x<n;x++)same_sign[i][x]=p.positive(x,i)
            ? (octant[0]|octant[i]) : ~(octant[0]|octant[i]);
        if(i==3)continue;
        int u=8-sides[i];
        pos[i]=same_sign[i][marked[i]];
        for(Mask a=0;a<bit(n);a++){
            Mask active=a&~fixed_pair[i];
            // Extra contacts with p_i, q_i use the two signs.
            bool ok=popcount(active)<=u && popcount(active&pos[i])<=3
                && popcount(active&~pos[i])<=2;
            int maximum=0;
            for(int c=0;c<4;c++){
                int w=popcount(octant[c]&active);
                if(w>u-3)ok=false;
                maximum+=(w==u-3);
            }
            fits[i][a]=ok && maximum<=1;
        }
    }
    assert(count==8);
    for(int x=0;x<n;x++)assert(owner[x]);
}
struct Slots {
    Mask spent[10]{};
    bool available(Mask a,Mask b)const{
        if(a&b)return false;
        for(Mask x=a;x;x&=x-1)
            if(spent[countr_zero(x)]&b)return false;
        return true;
    }
    bool record(Mask a,Mask b){
        if(!available(a,b))return false;
        for(Mask x=a;x;x&=x-1)spent[countr_zero(x)]|=b;
        for(Mask x=b;x;x&=x-1)spent[countr_zero(x)]|=a;
        return true;
    }
    Mask bases(int i,int z,int w)const{
        if(side[i]&bit(z))return owner[z];
        // An extra p_i contact also reaches the marked side.
        return bit(7+i) | ((pos[i]&bit(w)) ? owner[z] : Mask(0));
    }
    bool possible(int i,int x,int y,const Matrix& adj,const Matrix (&eq)[4])const{
        if(!i){
            if(!available(owner[x],owner[y]))return false;
            for(int j=1;j<=3;j++){
                if(adj[x]&eq[j][y]&same_sign[j][y])return false;
                if(adj[y]&eq[j][x]&same_sign[j][x])return false;
            }
            return true;
        }

        Mask u=eq[i][x], v=eq[i][y], group=u|v;
        Mask su=u&side[i], sv=v&side[i];
        if(su||sv){
            if(su && sv)return false;
            if(group&fixed_pair[i])return false;
            int z=countr_zero(su|sv);
            if(group&~same_sign[i][z])return false;
            if(popcount(group)>6-sides[i])return false;
            for(Mask w=group&~eq[i][z];w;w&=w-1)
                if(!available(owner[z],owner[countr_zero(w)]))return false;
        }else{
            if(i==3)return !(group&~same_sign[i][x]) && popcount(group)<=4-sides[i];
            if(!fits[i][group])return false;
            if(group&fixed_pair[i]){
                int z=marked[i];
                for(Mask w=group&~eq[i][z];w;w&=w-1){
                    int t=countr_zero(w);
                    if(!available(bases(i,z,t),owner[t]))return false;
                }
            }
        }
        return true;
    }

    bool record_merge(int i,Mask group,const Matrix& eq){
        Mask ends=side[i]|fixed_pair[i];
        if(!(group&ends))return true;
        int z=countr_zero(group&ends);
        for(Mask w=group&~eq[z];w;w&=w-1){
            int t=countr_zero(w);
            if(!record(bases(i,z,t),owner[t]))return false;
        }
        return true;
    }
};
