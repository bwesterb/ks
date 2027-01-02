// 107zzk. Cover all vertices by k triangles, then insert extra edges.
#include <cstdint>
#include <set>
#include <iostream>
using namespace std;
#include "keys.hpp"
#include "large-stars/real_path_signs.hpp"

struct Cover {
    int m,k;
    set<Graph> seen;
    uint64_t bare=0,steps=0,signs=0,checks=0,written=0;
    vector<Mask> bases;
    Graph forces;
    void colour(const Graph& g,Mask chosen,Mask forbidden){
        Mask options=0;
        for(Mask b:bases)if(!(chosen&b)){
            Mask u=b&~forbidden;
            if(!u)return;
            if(!options||size_of(u)<size_of(options))options=u;
        }
        if(!options){
            for(Mask s=chosen;s;s&=s-1)forces[first(s)]&=chosen;
            return;
        }
        for(Mask s=options;s;s&=s-1)colour(g,chosen|(s&-s),forbidden|g[first(s)]);
    }
    bool possible(const Graph& g,Mask low){
        if(m<20)return true;
        if(size_of(low)>6||(neighbours(g,low)&low))return false;
        ++checks;
        forces.fill(bit(m)-1);
        colour(g,0,0);
        // At m=20 (order of J in this file), the omitted part has
        // ten rays. Some axis implies the other two, and three
        // distinct further labels imply it. See 107zzk section 3.
        for(int i=0;i<m;i++)if(size_of(forces[i])>=3){
            int count=0;
            for(int j=0;j<m;j++)if(i!=j&&(forces[j]&bit(i)))++count;
            if(count>=3)return true;
        }
        return false;
    }
    void extras(const Graph& g,int lo,Mask low){
        ++steps;
        if(!Linear().reduce(g,m))return;
        ++signs;
        if(possible(g,low)){
            ++written;
            for(int i=0;i<m;i++)cout<<g[i]<<' ';
            cout<<'\n';
        }
        for(int i=lo/m;i<m;i++){
            Mask z=bit(i);
            for(int d=0;d<3;d++)z|=neighbours(g,z);
            Mask far=(bit(i)-1)&~z;
            if(i==lo/m)far&=~(bit(lo%m)-1);
            for(;far;far&=far-1){
                int j=first(far);
                Graph h=g;
                h[i]|=bit(j);h[j]|=bit(i);
                extras(h,i*m+j+1,low&~(bit(i)|bit(j)));
            }
        }
    }
    void visit(const Graph& g,int t,Mask left){
        if(size_of(left)>3*(k-t))return;
        if(!seen.insert(key(g,m)).second)return;
        if(t==k){
            assert(!left);
            ++bare;
            Mask low=0;
            for(int i=0;i<m;i++)if(size_of(g[i])==2)low|=bit(i);
            extras(g,0,low);
            return;
        }
        Mask far[active_limit];
        for(int i=0;i<m;i++){
            Mask z=bit(i);
            for(int d=0;d<3;d++)z|=neighbours(g,z);
            far[i]=(bit(i)-1)&~z;
        }
        // It is enough to take a triangle covering the first uncovered vertex.
        Mask must=left&-left;
        for(int i=2;i<m;i++)for(Mask s=far[i];s;s&=s-1){
            int j=first(s);
            for(Mask u=far[i]&far[j];u;u&=u-1){
                int x=first(u);
                Mask b=bit(x)|bit(i)|bit(j);
                if(must&&!(b&must))continue;
                Graph h=g;
                h[i]|=bit(x)|bit(j);
                h[j]|=bit(x)|bit(i);
                h[x]|=bit(i)|bit(j);
                bases.push_back(b);
                visit(h,t+1,left&~b);
                bases.pop_back();
            }
        }
    }
};

int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    assert(argc==4);
    int k=atoi(argv[1]);
    for(int m=atoi(argv[2]);m<=atoi(argv[3]);m++){
        Cover c{m,k};
        c.visit(Graph{},0,bit(m)-1);
        cerr<<k<<" "<<m<<" "<<c.bare<<" "<<c.steps<<" "<<c.signs<<" "<<c.checks<<" "<<c.written<<endl;
    }
}
