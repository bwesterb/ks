// 056l. Label each of the eight residual bases by a bit.
// The two bases containing y jointly have mask intersect.
// In mode 0, first is their common interior. Otherwise first
// and second index one endpoint in each of two sides with normal y.
Mask side[4], same_sign[4][Limit], owner[Limit], home[4][Limit];
Mask joint[4], intersect;
int first,second,mode,sides[4];
int min_y,min_private,min_mate,gaps;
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
        for(Mask b=a;b;b&=b-1)owner[countr_zero(b)]|=bit(count);
        ++count;
    };
    for(Mask a:p.triples)assign(a);
    intersect=0;
    for(int i=1;i<=3;i++){
        side[i]=joint[i]=0;
        sides[i]=p.edges[i].size();
        assert(sides[i]>=1 && sides[i]<=3);
        for(Mask a:p.edges[i]){
            side[i]|=a;
            for(Mask w=a;w;w&=w-1)home[i][countr_zero(w)]=bit(count);
            assign(a);
        }
        if(i==mode){
            for(Mask e:p.edges[i])if(e&(bit(first)|bit(second))){
                joint[i]|=e;
                intersect|=owner[countr_zero(e)];
            }
            assert(popcount(joint[i])==4);
        }
    }
    if(!mode)intersect=owner[first];
    assert(count==8 && popcount(intersect)==2);
    for(int x=0;x<n;x++)assert(popcount(owner[x])==1+(!mode && first==x));

    for(int i=1;i<=3;i++){
        for(int x=0;x<n;x++)same_sign[i][x]=p.positive(x,i)
            ? (octant[0]|octant[i]) : ~(octant[0]|octant[i]);
        int u=8-sides[i];
        for(Mask a=0;a<bit(n);a++){
            bool duplicate=(!mode && (a&bit(first)));
            bool ok=popcount(a)+duplicate<=u;
            int maximum=0;
            for(int c=0;c<4;c++){
                int w=popcount(octant[c]&a)+(duplicate && p.colour[first]==c);
                if(w>u-3)ok=false;
                maximum+=(w==u-3);
            }
            fits[i][a]=ok && maximum<=1;
        }
    }
}

// Index an extra pair. Use the spare top 18 bits of w[1] and
// w[2] for an interior touching a private ray of the wing.
// Which wing ray is determined by the sign class.
int wing_hit(int i,int x){return Bits*i+153+x;}
static_assert(Limit==18 && Bits==171);
struct Pair {int x,y;};
Pair both_ends[4*Bits];
Mask centre, bases[30];
int minimum[30];

struct Degrees {
    unsigned char m[30]{},k[30]{},cap[30]{};
    unsigned extra[30]{};
    bool prepare(const Pattern& p){
        // Interiors, unpaired side normals, four private wing
        // rays, then a,b,c. Wing bases A,D use bits 8,9.
        int next=n;
        int y=mode?-1:first;
        Pair link[8];
        int count=0;
        for(int x=0;x<n;x++)bases[x]=owner[x];
        for(int i=1;i<=3;i++){
            int old=-1;
            for(Mask e:p.edges[i]){
                if((e&joint[i]) && old!=-1)continue;
                int v=next++;
                if(e&joint[i])y=old=v;
                bases[v]=(e&joint[i])?intersect:home[i][countr_zero(e)];
                link[count++]={v,26+i};
                Mask all=(e&joint[i])?joint[i]:e;
                for(Mask q=all;q;q&=q-1)
                    for(Mask a=(bit(n)-1)&~side[i];a;a&=a-1){
                        int x=countr_zero(a);
                        both_ends[index_of(i,countr_zero(q),x)]={v,x};
                    }
            }
        }
        assert(next==23 && y>=0);
        for(int x=23;x<27;x++)bases[x]=bit(8+(x-23)/2);
        bases[27]=bit(8);
        bases[28]=bit(9);
        bases[29]=0;
        centre=bit(y)|bit(27)|bit(28);
        for(int i=1;i<=2;i++)
            for(int x=0;x<n;x++)
                both_ends[wing_hit(i,x)]={23+2*(i-1)+p.positive(x,i),x};
        for(int x=0;x<n;x++)for(int j=0;j<x;j++)
            both_ends[index_of(0,x,j)]={x,j};
        for(int x=0;x<30;x++){
            bool mate=(x!=y && (bases[x]&intersect));
            int z=x<23?int(mate):(x==29?2:1);
            minimum[x]=x==y?min_y:(x>=27?1:(mate?min_mate:min_private));
            if(x!=y && n<=x && x<23)minimum[x]=max(2,minimum[x]);
            cap[x]=(centre&bit(x))?4:5;
            k[x]=z+minimum[x];
        }
        for(int i=0;i<count;i++){
            if(!ok(link[i]))return false;
            add(link[i]);
        }
        return true;
    }

    // k stores z + q + max(current m, minimum m). A vertex's
    // own cap is reduced to 7 minus the k of each extra neighbour.
    int after(int x,int y)const{
        return k[x]+(m[x]>=minimum[x])+bool(bit(y)&centre);
    }
    bool ok(Pair p)const{
        auto [x,y]=p;
        assert(x!=y && !(extra[x]&bit(y)));
        int a=after(x,y),b=after(y,x);
        return a<=cap[x] && b<=cap[y] && a+b<=7;
    }
    void increase(int x,int y){
        int a=after(x,y);
        ++m[x];
        extra[x]|=bit(y);
        if(k[x]==a){
            cap[y]=min<int>(cap[y],7-a);
        }else{
            k[x]=a;
            for(unsigned q=extra[x];q;q&=q-1){
                int j=countr_zero(q);
                cap[j]=min<int>(cap[j],7-a);
            }
        }
    }
    void add(Pair p){increase(p.x,p.y);increase(p.y,p.x);}
};
struct Slots {
    Degrees score;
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
            if(group&paired[i])return false;
            int z=countr_zero(su|sv);
            if(group&~same_sign[i][z])return false;
            // Count untouched occurrences. A repeated interior in a side still contributes one.
            if(popcount(group&~side[i])+(!mode && (group&bit(first)))>4-sides[i])return false;
        }else if(i==3){
            // No wing pair here. Several interiors can still project to
            // the same line, even with no side in the projection group.
            if(group&~same_sign[i][x])return false;
            if(popcount(group)+(!mode && (group&bit(first)))>4-sides[i])return false;
        }else if(!fits[i][group])return false;

        Mask ends=side[i];
        if(group&ends){
            int z=countr_zero(group&ends);
            Mask basis=(joint[i]&bit(z))?intersect:home[i][z];
            for(Mask w=group&~eq[i][z]&~ends&same_sign[i][z];w;w&=w-1)
                if(!available(basis,owner[countr_zero(w)]))return false;
        }
        return true;
    }

    bool record_merge(int i,Mask group,const Matrix& eq){
        Mask ends=side[i];
        if(!(group&ends))return true;
        int z=countr_zero(group&ends);
        Mask basis=(joint[i]&bit(z))?intersect:home[i][z];
        for(Mask w=group&~eq[z]&~ends&same_sign[i][z];w;w&=w-1)
            if(!record(basis,owner[countr_zero(w)]))return false;
        return true;
    }
};
