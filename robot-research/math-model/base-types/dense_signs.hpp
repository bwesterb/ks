#ifndef DENSE_PARITY
#define DENSE_PARITY
#include <cassert>
#include <cstdint>
#include <algorithm>

// 056bp21. Each sign is one bit. Variables 0..350 encode pairwise
// dots, 351..359 the nine frame orientations, and bit 360 is constant.
struct Signs {
    using M=uint32_t;
    static constexpr int W=6,N=27*26/2+10;
    static int low(M a){assert(a);return __builtin_ctz(a);}
    static M b(int j){return M(1)<<j;}
    struct Row {
        uint64_t q[W];
        void flip(int i){q[i>>6]^=uint64_t(1)<<(i&63);}
        void sign(int i,int j){if(i>j)std::swap(i,j);if(i!=j)flip(j*(j-1)/2+i);}
        void orient(int f){flip(N-10+f);}
        void neg(){flip(N-1);}
    };
    Row basis[N];
    bool used[N]{};
    int pos=0,log[N];
    M *occ,*base,*row,*g;
    // Reduce by the lowest occupied pivot. Existing rows never change.
    bool add(Row r){
        for(int w=0;w<W;w++)while(r.q[w]){
            int k=64*w+__builtin_ctzll(r.q[w]);
            if(k==N-1)return false;
            if(!used[k]){
                used[k]=true;
                log[pos++]=k;
                basis[k]=r;
                return true;
            }
            for(int j=w;j<W;j++)r.q[j]^=basis[k].q[j];
        }
        return true;
    }
    void back(int mark){while(pos>mark)used[log[--pos]]=false;}
    static int next(M F,int i){M y=F&~(b(i+1)-1);return low(y?y:F);}
    // Two row relations, one column relation and a cofactor relation.
    bool contact(int i,int j,int f,int h){
        int a=next(row[f],i),u=next(row[f],a);
        int c=next(row[h],j),d=next(row[h],c);
        Row t{};
        t.sign(a,c);t.sign(a,d);t.sign(i,c);t.sign(i,d);t.neg();
        if(!add(t))return false;
        t={};
        t.sign(u,c);t.sign(u,d);t.sign(i,c);t.sign(i,d);t.neg();
        if(!add(t))return false;
        t={};
        t.sign(a,c);t.sign(u,c);t.sign(a,j);t.sign(u,j);t.neg();
        if(!add(t))return false;
        t={};
        t.orient(f);t.orient(h);t.sign(i,c);t.sign(a,j);t.sign(u,d);t.neg();
        return add(t);
    }
    bool cross(int i,int j){
        for(M t=occ[i];t;t&=t-1)for(M w=occ[j];w;w&=w-1){
            int f=low(t),h=low(w);
            if(!(row[f]&row[h])&&!contact(i,j,f,h))return false;
        }
        return true;
    }
    // For w orthogonal to i, v orthogonal to j, the product w.v
    // factors through the common normal. Use it directly when known.
    // Otherwise use the 2 by 2 minor with first mates a and d.
    bool paths(int i,int j,M left){
        M right=g[j]&~b(i);
        if(base[i]&b(j)){
            int c=low(base[i]&base[j]);
            for(M t=left&~b(c);t;t&=t-1)for(M s=right&~b(c);s;s&=s-1){
                int a=low(t),d=low(s);
                Row r{};r.sign(a,d);r.sign(a,c);r.sign(c,d);
                if(!add(r))return false;
            }
        }else{
            int a=low(base[i]),d=low(base[j]);
            for(M t=left&~b(a);t;t&=t-1)for(M s=right&~b(d);s;s&=s-1){
                int x=low(t),y=low(s);
                Row r{};r.sign(x,y);r.sign(x,d);r.sign(a,y);r.sign(a,d);
                if(!add(r))return false;
            }
        }
        return true;
    }
    bool init(int n,M* occurrence,M* internal,M* frames,M* graph){
        occ=occurrence;base=internal;row=frames;g=graph;
        for(int i=1;i<n;i++)for(M t=base[i]&(b(i)-1);t;t&=t-1){
            int j=low(t);
            if(!cross(i,j)||!paths(i,j,g[i]&~b(j)))return false;
        }
        return true;
    }
    // Include new paths centred at either adjacent edge as well.
    bool insert(int i,int j){
        if(!cross(i,j)||!paths(i,j,g[i]&~b(j)))return false;
        for(M t=g[i]&~b(j);t;t&=t-1)if(!paths(i,low(t),b(j)))return false;
        for(M t=g[j]&~b(i);t;t&=t-1)if(!paths(j,low(t),b(i)))return false;
        return true;
    }
};
#endif
