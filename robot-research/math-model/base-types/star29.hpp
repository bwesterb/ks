// 056g. There is one extra repeated ray besides the three axes.
// A base of each of the seven residual words is assigned one bit.
enum { INTERIOR, TWO_SIDES, WING };
int mode, marked;
Mask side[4], same_sign[4][Limit], owner[Limit], home[4][Limit];
Mask joint[4], fixed_pair[4], repeated, intersect;
int sides[4];
bool fits[4][1<<Limit];

int weight(Mask c){
    return popcount(c)+popcount(c&repeated);
}

void star_init(const Pattern& p) {
    int count=0;
    Mask octant[4]{};
    for(int x=0;x<n;x++){
        owner[x]=0;
        octant[p.colour[x]]|=bit(x);
    }
    auto assign=[&](Mask a){
        for(Mask b=a;b;b&=b-1)owner[countr_zero(b)]|=bit(count);
        ++count;
    };
    for(Mask a:p.triples)assign(a);
    intersect=0;
    for(int i=1;i<=3;i++){
        side[i]=joint[i]=fixed_pair[i]=0;
        sides[i]=p.edges[i].size();
        assert(sides[i]==1 || sides[i]==2);
        for(Mask a:p.edges[i]){
            if(mode==WING && (a&bit(marked)))fixed_pair[i]=a;
            else side[i]|=a;
            for(Mask w=a;w;w&=w-1)home[i][countr_zero(w)]=bit(count);
            assign(a);
        }
        // In the two-side case the two edges have the same normal.
        if(mode==TWO_SIDES && (side[i]&bit(marked))){
            assert(sides[i]==2);
            joint[i]=side[i];
            for(Mask e:p.edges[i])intersect|=home[i][countr_zero(e)];
        }
    }
    assert(count==7);
    repeated=0;
    for(int x=0;x<n;x++){
        assert(popcount(owner[x])==1||popcount(owner[x])==2);
        if(popcount(owner[x])==2){
            repeated|=bit(x);
            intersect=owner[x];
        }
    }
    assert(popcount(repeated)==int(mode==INTERIOR));
    assert(popcount(fixed_pair[1]|fixed_pair[2]|fixed_pair[3])==2*int(mode==WING));
    assert(popcount(intersect)==2*int(mode!=WING));

    for(int i=1;i<=3;i++){
        for(int x=0;x<n;x++)same_sign[i][x]=p.positive(x,i)
            ? (octant[0]|octant[i]) : ~(octant[0]|octant[i]);

        int u=7-sides[i];
        for(Mask a=0;a<bit(n);a++){
            // The through-axis pair may include a side normal. Its
            // two side endpoints are outside the untouched bases.
            Mask active=a&~fixed_pair[i];
            bool ok=weight(active)<=u;
            int maximum=0;
            for(int c=0;c<4;c++){
                int w=weight(octant[c]&active);
                if(w>u-3)ok=false;
                maximum+=(w==u-3);
            }
            fits[i][a]=ok && maximum<=1;
        }
    }
}

struct Slots {
    Mask spent[7]{}, paired[4]{};
    Slots(){
        for(Mask b=intersect;b;b&=b-1)spent[countr_zero(b)]|=intersect;
    }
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
            // Only the two edges with a common normal may merge.
            if(su && sv)return joint[i] && !(group&~joint[i]);
            if(group&fixed_pair[i])return false;
            int z=countr_zero(su|sv);
            if(group&~same_sign[i][z])return false;
            // Each side endpoint has exactly one untouched occurrence
            // fewer than its total number of residual occurrences.
            if(weight(group)-popcount(group&side[i])>3-sides[i])return false;
        }else if(!fits[i][group])return false;

        Mask ends=side[i]|fixed_pair[i];
        if(group&ends){
            int z=countr_zero(group&ends);
            Mask basis=joint[i]?intersect:home[i][z];
            for(Mask w=group&~eq[i][z]&~ends&same_sign[i][z];w;w&=w-1)
                if(!available(basis,owner[countr_zero(w)]))return false;
        }
        return true;
    }

    bool record_merge(int i,Mask group,const Matrix& eq){
        Mask ends=side[i]|fixed_pair[i];
        if(!(group&ends))return true;
        int z=countr_zero(group&ends);
        Mask basis=joint[i]?intersect:home[i][z];
        for(Mask w=group&~eq[z]&~ends&same_sign[i][z];w;w&=w-1)
            if(!record(basis,owner[countr_zero(w)]))return false;
        return true;
    }
};
