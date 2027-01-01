// 101zj. Signs of dot products from projected directions and three-edge walks.
long long schedules, roots;

struct Projected {
    struct Point {
        Mask d[2][30]{};
    } p;
    Mask hor;
    int pos[30], side[30][30];
    void rollback(const Point& old){ p=old; }

    // The two middle vertices are active. Each determinant sign
    // is minus the orientation of its outer projected directions.
    bool path(int i,int x,int y,int j){
        int a=side[i][y],b=side[x][j];
        if(!(a&&b))return false;
        int s=a!=b;
        if(p.d[s^1][i]&bit(j))return false;
        p.d[s][i]|=bit(j);p.d[s][j]|=bit(i);
        return true;
    }
    // Called before inserting a new active edge. It occurs in
    // the middle or at one end of every new walk of length three.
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
    // The position scale is ng per right angle. Orthogonal
    // projections give a positive dot product for active pairs.
    bool start(const Mask *g,int n,int ng,Mask h){
        hor=h;
        p={};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int diff=(pos[j]-pos[i]+4*ng)%(4*ng);
            int d=min(diff,4*ng-diff);
            side[i][j]=(d==0 || d==2*ng)? 0 : (diff<2*ng?1:-1);
            if((h&(bit(i)|bit(j)))&&d==ng){
                assert(g[i]&bit(j));
            }else if(d<=ng){
                if(g[i]&bit(j))return false;
                p.d[0][i]|=bit(j);
            }else if(h&(bit(i)|bit(j))){
                if(g[i]&bit(j))return false;
                p.d[1][i]|=bit(j);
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
