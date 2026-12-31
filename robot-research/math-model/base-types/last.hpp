// 056j. Plane 1 has a pair of private rays, plane 2 a pair
// containing the marked side normal, plane 3 no pair. The two
// sides of the isolated centre have common label mode.
Mask side[4], same_sign[4][Limit], owner[Limit], home[4][Limit];
Mask joint[4], fixed_pair[4], intersect;
int marked, first, second, mode;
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
        assert(count<8);
        for(Mask b=a;b;b&=b-1){
            int x=countr_zero(b);
            assert(!owner[x]);
            owner[x]=bit(count);
        }
        ++count;
    };
    for(Mask a:p.triples)assign(a);
    intersect=0;
    for(int i=1;i<=3;i++){
        side[i]=joint[i]=fixed_pair[i]=0;
        sides[i]=p.edges[i].size();
        assert(sides[i]==2 || sides[i]==3);
        for(Mask a:p.edges[i]){
            if(i==2 && (a&bit(marked)))fixed_pair[i]=a;
            else side[i]|=a;
            for(Mask w=a;w;w&=w-1)home[i][countr_zero(w)]=bit(count);
            assign(a);
        }
        if(i==mode){
            assert(sides[i]==3);
            for(Mask e:p.edges[i])if(e&(bit(first)|bit(second))){
                joint[i]|=e;
                intersect|=owner[countr_zero(e)];
            }
            assert(popcount(joint[i])==4 && !(joint[i]&fixed_pair[i]));
        }
    }
    assert(count==8);
    assert(popcount(fixed_pair[2])==2 && popcount(intersect)==2);
    for(int x=0;x<n;x++)assert(popcount(owner[x])==1);

    for(int i=1;i<=3;i++){
        for(int x=0;x<n;x++)same_sign[i][x]=p.positive(x,i)
            ? (octant[0]|octant[i]) : ~(octant[0]|octant[i]);

        int u=8-sides[i];
        for(Mask a=0;a<bit(n);a++){
            // The through-axis pair may include a side normal. Its
            // two side endpoints are outside the untouched bases.
            Mask active=a&~fixed_pair[i];
            bool ok=popcount(active)<=u;
            int maximum=0;
            for(int c=0;c<4;c++){
                int w=popcount(octant[c]&active);
                if(w>u-3)ok=false;
                maximum+=(w==u-3);
            }
            fits[i][a]=ok && maximum<=1;
        }
    }
}

struct Slots {
    Mask spent[8]{}, paired[4]{};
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
            // The own endpoints do not contribute to the weight.
            if(popcount(group)-popcount(group&side[i])>4-sides[i])return false;
        }else if(i==3){
            if((group&~same_sign[i][x]) || popcount(group)>4-sides[i])return false;
        }else if(!fits[i][group])return false;

        Mask ends=side[i]|fixed_pair[i];
        if(group&ends){
            int z=countr_zero(group&ends);
            Mask basis=(joint[i]&bit(z))?intersect:home[i][z];
            for(Mask w=group&~eq[i][z]&~ends&same_sign[i][z];w;w&=w-1)
                if(!available(basis,owner[countr_zero(w)]))return false;
        }
        return true;
    }

    bool record_merge(int i,Mask group,const Matrix& eq){
        Mask ends=side[i]|fixed_pair[i];
        if(!(group&ends))return true;
        int z=countr_zero(group&ends);
        Mask basis=(joint[i]&bit(z))?intersect:home[i][z];
        for(Mask w=group&~eq[z]&~ends&same_sign[i][z];w;w&=w-1)
            if(!record(basis,owner[countr_zero(w)]))return false;
        return true;
    }
};
