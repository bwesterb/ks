// 101zo. The same determinants as in external_paths.hpp.
// All angular positions are repeated after 4g slots.
long long schedules, roots;

struct Projected {
    struct Point {
        Mask d[2][30]{};
    } p;
    Mask hor;
    int pos[30], span;
    signed char table[72][72];
    void rollback(const Point& old){ p=old; }

    bool path(int i,int x,int y,int j){
        int a=table[pos[i]][pos[y]],b=table[pos[x]][pos[j]];
        if(!(a&&b))return false;
        int s=a!=b;
        if(p.d[s^1][i]&bit(j))return false;
        p.d[s][i]|=bit(j);p.d[s][j]|=bit(i);
        return true;
    }
    bool extend(int x,int y,const Mask *g){
        for(Mask a=g[x];a;a&=a-1){
            int i=low(a);
            for(Mask b=g[y];b;b&=b-1)if(!path(i,x,y,low(b)))return false;
            if(hor&bit(i))continue;
            for(Mask b=g[i]&~bit(x);b;b&=b-1)if(!path(y,x,i,low(b)))return false;
        }
        for(Mask b=g[y]&~hor;b;b&=b-1){
            int j=low(b);
            for(Mask a=g[j]&~bit(y);a;a&=a-1)if(!path(x,y,j,low(a)))return false;
        }
        return true;
    }
    bool start(const Mask *g,int n,int ng,Mask h){
        int turns=ng*4;
        if(turns!=span){
            span=turns;assert(0<turns&&turns<=72);
            for(int i=0;i<turns;i++)for(int j=0;j<turns;j++){
                int diff=(j-i+turns)%turns;
                table[i][j]=diff==0 || diff==2*ng ? 0 : diff<2*ng ? 1 : -1;
            }
        }
        hor=h;
        // Locate all positions strictly less than a quarter-turn away
        // and exactly a quarter-turn away. The window centred at slot
        // i runs from i+3g+1 to i+5g-1 in the repeated array.
        Mask at[9*18]{},near[72],square[72],cur=0;
        for(int i=0;i<n;++i){
            at[pos[i]]|=bit(i);
            at[pos[i]+turns]|=bit(i);
            if(pos[i]<ng)at[pos[i]+2*turns]|=bit(i);
        }
        for(int j=3*ng+1;j<5*ng;j++)cur|=at[j];
        for(int k=0;k<turns;++k){
            near[k]=cur;
            square[k]=at[k+3*ng]|at[k+5*ng];
            cur^=at[k+3*ng+1]|at[k+5*ng];
        }
        for(int i=0;i<n;++i){
            Mask a=near[pos[i]], b=square[pos[i]];
            if(h&bit(i)){
                assert(g[i]==b);
                p.d[0][i]=a;
                p.d[1][i]=(bit(n)-1)&~(a|b);
            }else{
                assert((h&b)==(h&g[i]));
                if((a|(b&~h))&g[i])return false;
                p.d[0][i]=a|(b&~h);
                p.d[1][i]=h&~(a|b);
            }
        }
        for(int x=0;x<n;++x)if(!(h&bit(x)))
            for(Mask s=g[x]&(bit(x)-1)&~h;s;s&=s-1){
                int y=low(s);
                for(Mask a=g[x]&~bit(y);a;a&=a-1)
                    for(Mask b=g[y]&~bit(x);b;b&=b-1)
                        if(!path(low(a),x,y,low(b)))return false;
            }
        return true;
    }
} signs;
