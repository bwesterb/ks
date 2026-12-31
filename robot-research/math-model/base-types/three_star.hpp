// Contact and capacity tests for three disjoint bowties.
Mask home[9], owner[Limit], normals[4][Limit], hall[4], same_sign[4][Limit];
Mask centres, overlap[10], octant[4];
int sides[4], degree[4][Limit], limit[4][Limit];
bool cc;

inline int weight(Mask set){ return popcount(set)+popcount(set&centres); }

bool fits(Mask a){
    int u=9-sides[1];
    if(weight(a)>u || weight(a&(octant[0]|octant[1]))>4 ||
       weight(a&(octant[2]|octant[3]))>4)return false;
    int maxcnt=0;
    for(int c=0;c<4;c++){
        int w=weight(a&octant[c]);
        if(w>u-3)return false;
        maxcnt+=(w==u-3);
    }
    return maxcnt<=1;
}

void star_init(const Pattern& p){
    for(auto& d:octant)d=0;
    for(auto& d:overlap)d=0;
    centres=0;
    cc=false;
    for(int x=0;x<n;x++){
        owner[x]=0;
        octant[p.colour[x]]|=bit(x);
        for(int j=0;j<9;j++)if(home[j]&bit(x))owner[x]|=bit(j);
        assert(popcount(owner[x])==1||popcount(owner[x])==2);
        if(popcount(owner[x])==2)centres|=bit(x);
    }
    for(int j=0;j<4;j++)overlap[j]|=bit(j^1);
    auto label=[&](Mask a){
        int i=0;
        for(;a;a&=a-1)i^=p.colour[countr_zero(a)];
        return i;
    };
    for(int i=1;i<=3;i++){
        hall[i]=0;
        sides[i]=p.edges[i].size();
        assert(sides[i]>=2 && sides[i]<=4);
        for(int x=0;x<n;x++)same_sign[i][x]=p.positive(x,i)
            ? (octant[0]|octant[i]) : ~(octant[0]|octant[i]);
        for(int j=0;j<9;j++){
            Mask a=home[j];
            if(popcount(a)!=2 || label(a)!=i)continue;
            assert(!(hall[i]&a));
            hall[i]|=a;
            Mask hosts=bit(j);
            bool twice=j<4 && !(a&centres);
            if(twice){
                hosts|=bit(j^1);
                assert(popcount(home[j^1])==2 && label(home[j^1])==i);
                if(i==1)cc=true;
            }
            int z=popcount(a&centres);
            assert(z<=1);
            // Axis i has k = s_i+[i!=1]. Every side normal
            // already uses z+1+[i=1] of its k allowance.
            int cap=min(5-int(twice),7-sides[i]-(i!=1))-z-1-(i==1);
            for(Mask rem=a;rem;rem&=rem-1){
                int x=countr_zero(rem);
                normals[i][x]=hosts;
                degree[i][x]=z;
                limit[i][x]=cap;
            }
            if(i==1){
                overlap[9]|=hosts;
                for(Mask t=hosts;t;t&=t-1)overlap[countr_zero(t)]|=bit(9);
            }
        }
        assert(popcount(hall[i])==2*sides[i]);
    }
}

struct Slots {
    Mask spent[10]{}, paired[4]{};
    Slots(){for(int j=0;j<10;j++)spent[j]=overlap[j];}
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
        Mask at=group&hall[i];
        if(!at){
            if(i==1)return fits(group);
            return !(group&~same_sign[i][x]) && weight(group)<=5-sides[i];
        }
        int z=countr_zero(at);
        if(group&~same_sign[i][z])return false;
        Mask hosts=normals[i][z];
        for(Mask t=at;t;t&=t-1)if(normals[i][countr_zero(t)]!=hosts)return false;
        Mask added=group&~hall[i];
        if(weight(added)>limit[i][z] || weight(added)+degree[i][z]>5-sides[i])return false;
        for(Mask w=added&~eq[i][z];w;w&=w-1)
            if(!available(hosts,owner[countr_zero(w)]))return false;
        return true;
    }
    bool record_merge(int i,Mask group,const Matrix& eq){
        Mask at=group&hall[i];
        if(!at)return true;
        int z=countr_zero(at);
        for(Mask w=group&~eq[z]&~hall[i];w;w&=w-1)
            if(!record(normals[i][z],owner[countr_zero(w)]))return false;
        return true;
    }
};
