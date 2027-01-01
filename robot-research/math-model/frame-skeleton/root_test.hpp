// Rooted path test for the signed side forest. Bits in 'needs'
// are incident edges pointing towards the root of their component.
struct Bend {
    Mask onward[Limit][Limit]{};
    Mask path[Limit][Limit]{};
    Mask reach[Limit]{},needs[Limit]{},family[Limit]{};
    int sides=0;
    bool test(const Matrix& g,const Matrix& f){
        for(int x=0;x<n;++x){
            family[x]=bit(x);
            for(Mask q=f[x];q;q&=q-1){
                int y=countr_zero(q);
                Mask seen=bit(x),p=bit(y);
                while(p){
                    int j=countr_zero(p);p&=p-1;
                    onward[x][j]=bit(y);seen|=bit(j);p|=f[j]&~seen;
                }
                path[x][y]=seen&~bit(x);
                family[x]|=seen;
                sides++;
            }
        }
        sides/=2;
        for(int x=0;x<n;++x){
            reach[x]=family[x];
            for(Mask q=g[x]&family[x]&~f[x];q;q&=q-1){
                int y=countr_zero(q);
                Mask z=onward[x][y];
                assert(z);
                needs[x]|=z;
                if(!has_single_bit(needs[x]))return false;
                reach[x]&=path[x][countr_zero(z)];
            }
        }
        for(int x=0;x<n;++x)if(needs[x])for(Mask s=family[x];s;s&=s-1){
            auto& u=reach[countr_zero(s)];
            u&=reach[x];if(!u)return false;
        }
        for(int x=0;x<n;++x){
            for(Mask s=f[x];s;s&=s-1){
                int j=countr_zero(s);
                if(!(reach[x]&~path[x][j]))needs[x]|=bit(j);
            }
            assert(popcount(needs[x])<=1);
        }
        return true;
    }
};
