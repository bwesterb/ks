#ifndef KS_LOG_BOUNDS_HPP
#define KS_LOG_BOUNDS_HPP
// 091o. Quantitative version of the signed log orders on interior rays.
// All quantities are scaled by 32. Treat the positive sentinel as
// infinity in upper bounds, and the negative sentinel as finite.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <istream>
#include <vector>

namespace log_bounds {
constexpr int Q=32, L=10*Q, Inf=1<<20;
struct Table {
    int a[L+1],b[L+1];
    void read(std::istream& in){
        for(int i=0;i<=L;i++){
            if(!(in>>a[i]>>b[i]))throw 1;
            assert(-Q<=a[i]&&a[i]<=0&&-L<=b[i]&&b[i]<=L);
        }
        assert(a[L]==0&&b[L]==L);
    }
    // Upper bounds with error at most one unit for finite inputs.
    // F(t) = -Q log2(1+2^(t/Q)), G(t) = Q log2(2^(-t/Q)-1).
    int F(int t)const{
        if(t>0)return F(-t)-t;
        return t < -L?0:a[-t];
    }
    int G(int t)const{
        if(t>=0)return -Inf; // F only takes negative values
        return t < -L?-t:b[-t];
    }
};

// A term (h,x,y) denotes signed coordinate x minus signed coordinate y
// in the h-th plane. The indices 2i and 2i+1 for ray i are opposites.
struct Term {
    int h,x,y;
    Term rev()const{return {h,y,x};}
};
struct Equation {Term u,v,w;};

template<int Limit> struct Check {
    static constexpr int M=2*Limit;
    int n;
    Table table;
    std::vector<Equation> edges;
    std::uint64_t nodes=0;
    struct Box {
        int a[3][M][M];
        bool dirty;
        int hi(Term b)const{return a[b.h][b.x][b.y];}
        int lo(Term b)const{return -hi(b.rev());}
        void put(Term b,int v){
            auto [h,x,y]=b;
            v=std::max(v,-Inf);
            if(v<a[h][x][y]){
                dirty=true;
                a[h][x][y]=a[h][y^1][x^1]=v;
            }
        }
    };
    Box initial{};
    void init(int count){
        assert(count>0&&count<=Limit);
        n=2*count;
        edges.clear();
        for(auto& p:initial.a)for(int x=0;x<n;x++)for(int y=0;y<n;y++)
            p[x][y]=x==y?0:Inf;
    }
    // d is the XOR of the two octants. For the common projection
    // class, plane h is numbered 1,2,3 as in 047d.
    void merge(int h,int d,int i,int j){
        Term k{h-1,2*i,2*j+(d!=0&&d!=h)};
        initial.put(k,0);initial.put(k.rev(),0);
    }
    void edge(int d,int i,int j){
        assert(1<=d&&d<=3);
        edges.push_back({{d%3,2*i,2*j+1},{(d+1)%3,2*i+1,2*j},
                         {d-1,2*i,2*j+1}});
    }
    bool contract(Box& box)const{
        for(int pass=0;pass<40;pass++){
            box.dirty=false;
            for(int h=0;h<3;h++){
                auto& p=box.a[h];
                // Addition of upper bounds along paths.
                for(int k=0;k<n;k++){
                    if(p[k][k]<0)return false;
                    for(int x=0;x<n;x++)if(p[x][k]<Inf)
                        for(int y=0;y<n;y++)if(p[k][y]<Inf){
                            int v=std::max(-Inf,p[x][k]+p[k][y]);
                            if(v<p[x][y])p[x][y]=v,box.dirty=true;
                        }
                }
                for(int x=0;x<n;x++)for(int y=0;y<n;y++){
                    // x-y = (2x + (-2y))/2. Adding 1 before division
                    // rounds up or weakens that bound by at most one.
                    if(p[x][x^1]<Inf&&p[y^1][y]<Inf)
                        box.put({h,x,y},(p[x][x^1]+p[y^1][y]+1)/2);
                    // The three cyclic coordinates sum to zero.
                    int i=box.a[(h+1)%3][y][x],j=box.a[(h+2)%3][y][x];
                    if(i<Inf&&j<Inf)box.put({h,x,y},i+j);
                }
            }
            for(auto [u,v,w]:edges){
                // u=F(w), v=F(-w), both strictly negative.
                if(box.lo(u)>=0||box.lo(v)>=0)return false;
                box.put(w,table.G(box.lo(u)));
                box.put(w.rev(),table.G(box.lo(v)));
                if(box.hi(u)<0)box.put(w.rev(),-table.G(box.hi(u))+1);
                if(box.hi(v)<0)box.put(w,-table.G(box.hi(v))+1);
                box.put(u,table.F(box.lo(w)));
                box.put(v,table.F(-box.hi(w)));
                box.put(u.rev(),-table.F(box.hi(w))+1);
                box.put(v.rev(),-table.F(-box.lo(w))+1);
            }
            for(auto& p:box.a)for(int i=0;i<n;i++)if(p[i][i]<0)return false;
            if(!box.dirty)break;
        }
        return true;
    }
    bool exclude(Box& box,int depth){
        ++nodes;
        if(!contract(box))return true;
        if(depth<=0)return false;
        int best=0,cut=0;
        Term w{};
        for(auto e:edges){
            int l=std::max(-5*Q,box.lo(e.w)),r=std::min(5*Q,box.hi(e.w));
            if(r-l>best)best=r-l,w=e.w,cut=(r+l)/2;
        }
        if(best<=2)return false;
        Box other=box;
        box.put(w,cut);other.put(w.rev(),-cut);
        return exclude(box,depth-1)&&exclude(other,depth-1);
    }
    bool refuted(int depth){
        return exclude(initial,depth);
    }
};
}
#endif
