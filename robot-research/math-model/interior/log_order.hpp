// 047d. Index 2x means l_i(x), index 2x+1 means -l_i(x).
// Bits in strict[x] denote larger signed variables, in eq[x] equal ones.
// Missing comparisons need not be decided.
static_assert(Limit<=14);
struct LogOrder {
    struct Plane {
        Mask strict[2*Limit]{},eq[2*Limit]{};
        Mask dirty=0;
        void impose(int x,Mask s,Mask e){
            if((s&~strict[x])|(e&~eq[x])){
                strict[x]|=s;
                eq[x]|=e;
                dirty|=bit(x);
            }
        }
        // L(x) < L(y), L(x^1)=-L(x)
        void lt(int x,int y){
            impose(x,bit(y),0);
            impose(y^1,bit(x^1),0);
        }
        void merge(int x,int y){
            impose(x,0,bit(y));
            impose(y,0,bit(x));
            impose(x^1,0,bit(y^1));
            impose(y^1,0,bit(x^1));
        }
    };
    Plane row[4];
    static Mask bar(Mask x){
        return ((x&0x55555555)<<1)|((x&0xaaaaaaaa)>>1);
    }
    void fill(){
        for(int i=1;i<=3;i++)
            for(int x=0;x<2*n;x++)row[i].eq[x]=bit(x);
    }
    void edge(int d,int x,int y){
        assert(num<MaxEdges); links[num++]={x,y,d};
        int j=cyclic(d),k=cyclic(j);
        row[j].lt(2*x,2*y+1); // lj(x)+lj(y)<0
        row[k].lt(2*x+1,2*y); // lk(x)+lk(y)>0
    }
    void merge(int i,int d,int x,int y){
        row[i].merge(2*x,2*y+int(d && d!=i));
    }
    bool simple(){
        while(row[1].dirty || row[2].dirty || row[3].dirty)
            for(int i=1;i<=3;i++){
                Plane& p=row[i];
                auto& a=row[cyclic(i)];
                auto& b=row[cyclic(cyclic(i))];
                while(p.dirty){
                    int x=countr_zero(p.dirty);
                    p.dirty&=p.dirty-1;
                    Mask s=p.strict[x],e=p.eq[x];
                    if((s&e) || (s&bar(p.strict[x^1])))return false;
                    // Close through x from new targets and from existing sources.
                    for(Mask u=e;u;u&=u-1){
                        int y=countr_zero(u);
                        e|=p.eq[y];s|=p.strict[y];
                    }
                    for(Mask u=s;u;u&=u-1){
                        int y=countr_zero(u);
                        s|=p.strict[y]|p.eq[y];
                    }
                    if(s&e)return false;
                    p.impose(x,s,e);
                    for(Mask u=e&~bit(x);u;u&=u-1)
                        p.impose(countr_zero(u),s,e);
                    for(Mask u=p.strict[x^1];u;u&=u-1)
                        p.impose(countr_zero(u)^1,s|e,0);
                    // Sum of the three coordinates is zero.
                    a.impose(x^1,bar((s&(b.strict[x]|b.eq[x]))|(e&b.strict[x])),bar(e&b.eq[x]));
                    b.impose(x^1,bar((s&(a.strict[x]|a.eq[x]))|(e&a.strict[x])),bar(e&a.eq[x]));
                }
            }
        return true;
    }
    struct Edge { int x,y,d; };
    static constexpr int MaxEdges=45;
    Edge links[MaxEdges]{};
    int num=0;
    // For edges with the same exceptional coordinate d, sums of
    // l_d, -l_j and -l_k compare in the same direction. Test both
    // matchings of endpoints and propagate each known comparison.
    bool possible(Edge p,Edge q){
        int x=p.x,y=p.y,z=q.x,w=q.y;
        bool less=false,equal=false,more=false;
        for(int i=1;i<=3;i++){
            Plane& h=row[i];
            int a=2*x+(p.d!=i),b=2*y+(p.d!=i);
            int c=2*z+(p.d!=i),d=2*w+(p.d!=i);
            Mask s=h.strict[a],t=h.strict[b],u=h.eq[a],v=h.eq[b];
            Mask f=h.strict[a^1],g=h.strict[b^1];
            less|=((s&bit(c))&&((t|v)&bit(d))) || ((u&bit(c))&&(t&bit(d))) ||
                  ((s&bit(d))&&((t|v)&bit(c))) || ((u&bit(d))&&(t&bit(c)));
            more|=((f&bit(c^1))&&((g&bit(d^1))||(v&bit(d)))) || ((u&bit(c))&&(g&bit(d^1))) ||
                  ((f&bit(d^1))&&((g&bit(c^1))||(v&bit(c)))) || ((u&bit(d))&&(g&bit(c^1)));
            equal|=((u&bit(c))&&(v&bit(d))) || ((u&bit(d))&&(v&bit(c)));
        }
        if(!(less||more||equal))return true;
        if(less+more+equal>1)return false;
        if(more){swap(x,z);swap(y,w);}
        for(int i=1;i<=3;i++){
            Plane& h=row[i];
            int a=2*x+(p.d!=i),b=2*y+(p.d!=i);
            int c=2*z+(p.d!=i),d=2*w+(p.d!=i);
            auto compare=[&](int a,int b,int c,int d){
                if(h.strict[c]&bit(a))h.lt(b,d);
                else if(h.eq[c]&bit(a)){
                    if(equal)h.merge(b,d);
                    else h.lt(b,d);
                }else if(equal && h.strict[a]&bit(c))h.lt(d,b);
            };
            compare(a,b,c,d);
            compare(b,a,d,c);
            compare(a,b,d,c);
            compare(b,a,c,d);
        }
        return true;
    }
    bool ok(){
        for(;;){
            if(!simple())return false;
            for(int i=0;i<num;i++)for(int j=0;j<i;j++)
                if(links[i].d==links[j].d&&!possible(links[i],links[j]))return false;
            if(!(row[1].dirty || row[2].dirty || row[3].dirty))return true;
        }
    }
    bool allowed(int i,int d,int x,int y)const{
        int a=2*x,b=2*y;
        if(!i){
            int j=cyclic(d),k=cyclic(j);
            return !(((row[j].strict[a^1]|row[j].eq[a^1])&bit(b))|
                     ((row[k].strict[a]|row[k].eq[a])&bit(b^1)));
        }
        b+=int(d && d!=i);
        return !((row[i].strict[a]&bit(b))|(row[i].strict[a^1]&bit(b^1)));
    }
};
