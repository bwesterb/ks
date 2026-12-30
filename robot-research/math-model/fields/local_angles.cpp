// Graph tests for local angular data, using only adjacency.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

using Mask = unsigned long long;
Mask bit(int x) { return Mask(1)<<x; }
int low(Mask x) { assert(x); return __builtin_ctzll(x); }
int count(Mask x) { return __builtin_popcountll(x); }

struct Graph {
    Mask g[64]{}, all;
    int n, mindeg=64;
    int index[64][64]{};
    std::vector<std::pair<int,int>> edges;
    std::vector<int> parent;
    explicit Graph(const std::string& s) {
        n = s.at(0)-63;
        assert(3<=n && n<=62);
        all = bit(n)-1;
        int k=0;
        for(int j=0; j<n; ++j) for(int i=0; i<j; ++i,++k) {
            if(((s.at(1+k/6)-63)>>(5-k%6))&1) {
                g[i] |= bit(j);
                g[j] |= bit(i);
                index[i][j] = index[j][i] = edges.size();
                edges.emplace_back(i,j);
            }
        }
        assert(s.size()==size_t(1+(k+5)/6));
        for(int j=0; j<n; ++j) {
            mindeg=std::min(mindeg,count(g[j]));
            for(int i=0; i<j; ++i) assert(count(g[i]&g[j])<=1);
        }
        parent.resize(edges.size());
        std::iota(parent.begin(),parent.end(),0);
    }
    int find(int x) {
        return parent[x]==x?x:parent[x]=find(parent[x]);
    }
    bool merge(int x,int y) {
        x=find(x); y=find(y);
        if(x==y) return false;
        if(x>y) std::swap(x,y);
        parent[y]=x;
        return true;
    }
    int path[64]{};
    bool one_pentagon=false;
    void cycles(int len,int want,Mask forbidden) {
        assert(2<=len && len<want && want<=7);
        int f=path[0],x=path[len-1];
        Mask choices=g[x]&~forbidden;
        if(len==want-1) choices&=g[f]&~(bit(path[1])-1);
        else choices&=~g[f];
        while(choices) {
            int v=low(choices);
            choices&=choices-1;
            path[len]=v;
            if(len==want-1) {
                if(want==5 && !one_pentagon) {
                    Mask rays=0;
                    for(int i=0;i<want;++i)rays|=bit(path[i]);
                    one_pentagon=(close(rays)==all);
                }
                int root=index[f][v];
                for(int i=1;i<=6;++i) if(i<=len) merge(root,index[path[i-1]][path[i]]);
            } else cycles(len+1,want,forbidden|g[x]|bit(v));
        }
    }
    void glue(int length) {
        for(int i=0;i<n;++i) {
            path[0]=i;
            Mask small=bit(i+1)-1;
            for(Mask r=g[i]&~small;r;r&=r-1) {
                int j=path[1]=low(r);
                cycles(2,length,small|bit(j));
            }
        }
    }
    int roots() {
        int z=0;
        for(int i=0;i<(int)edges.size();++i) if(find(i)==i)++z;
        return z;
    }
    std::vector<Mask> blocks() {
        std::vector<Mask> z(edges.size(),0);
        for(int i=0;i<(int)edges.size();++i) {
            auto [u,v]=edges[i];
            z[find(i)]|=g[u]|g[v];
        }
        return z;
    }
    Mask close(Mask known) const {
        Mask seen=0,todo=known;
        while(todo) {
            int v=low(todo);
            todo&=todo-1;
            Mask add=g[v]&seen&~known;
            seen|=g[v];
            known|=add;
            todo|=add;
        }
        return known;
    }

    bool pick(Mask base,Mask candidates,int k) const {
        if(!k) return close(base)==all;
        for(Mask a=candidates;a;a&=a-1)
            if(pick(base|bit(low(a)),a&(a-1),k-1))return true;
        return false;
    }

    int starts() const {
        for(int k=2;k<=4;++k) for(auto [u,v]:edges) {
            Mask base=bit(u)|bit(v);
            Mask candidates=(g[u]^g[v])&~base;
            if(pick(base,candidates,k))return k;
        }
        return 5; // No certificate with at most four starts.
    }
};

int main() {
    int total=0, selected=0, seed[6]{}, single[8]{}, near[8]{}, forced[8]{};
    std::string s;
    while(std::getline(std::cin,s)) {
        ++total;
        Graph g(s);
        if(g.mindeg<3)continue;
        ++selected;
        int k=g.starts();
        ++seed[k];
        for(int len=5;len<=7;++len) {
            g.glue(len);
            if(len==5)assert((k==2)==g.one_pentagon);
            int kind=0;
            if(g.roots()==1)++single[len];
            for(Mask stars:g.blocks()) if(stars) {
                if(stars==g.all){kind=2;break;}
                if(!kind && g.close(stars)==g.all) kind=1;
            }
            near[len]+=kind==2;
            forced[len]+=kind>=1;
        }
    }
    assert(std::cin.eof());
    std::cout << "total " << total << " tested " << selected << " starts";
    for(int k=2;k<=5;++k)std::cout << " " << seed[k];
    std::cout << "\n";
    for(int k=5;k<=7;++k)
        std::cout << k << " " << single[k] << " " << near[k] << " "
                  << forced[k] << "\n";
}
