// 067k. Test angular incidences starting with at most six zero frames.
// Each row has n,r,t, n masks of the incident frames (listed first),
// then n masks of additional known nonedges. Compile with C++20.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
using namespace std;

using Mask = uint64_t;
Mask bit(int j) { return Mask(1)<<j; }
#define EACH(i,S) for(Mask i##_ls=(S),i; i##_ls&&((i=countr_zero(i##_ls)),true); i##_ls&=i##_ls-1)

struct Model {
    int size;
    Mask adj[10]{};
    explicit Model(bool petersen) : size(petersen ? 10 : 7) {
        if (petersen) {
            unsigned a[10], k=0;
            for (unsigned i=1;i<32;++i) if (popcount(i)==2) a[k++]=i;
            for (int i=0;i<10;++i) for (int j=0;j<10;++j)
                if (!(a[i]&a[j])) adj[i]|=bit(j);
        } else {
            for (int i=0;i<3;++i) {
                adj[i]=(7^bit(i))|bit(i+3);
                adj[i+3]=bit(i)|bit(6);
            }
            adj[6]=56;
        }
    }

    bool place(Mask marked, const Mask *graph, const Mask *no, Mask *can) const {
        if (!marked) return true;
        int least=11,x=-1;
        EACH(i,marked) {
            int r=popcount(can[i]);
            if (!r) return false;
            if (r<least) { x=i; least=r; }
        }
        Mask rest=marked^bit(x), old[64];
        EACH(i,rest) old[i]=can[i];
        EACH(j,can[x]) {
            EACH(i,rest) {
                can[i]=old[i]&~bit(j);
                if (graph[i]&bit(x)) can[i]&=adj[j];
                if (no[i]&bit(x)) can[i]&=~adj[j];
            }
            if (place(rest,graph,no,can)) return true;
        }
        return false;
    }

    bool possible(Mask marked,const Mask *graph,const Mask *no) const {
        if (popcount(marked)>size) return false;
        Mask can[64];
        EACH(i,marked) {
            if (popcount(graph[i]&marked)>3) return false;
            can[i]=bit(size)-1;
        }
        return place(marked,graph,no,can);
    }
};
const Model petersen(true), triangle(false);

struct Test {
    int n,r,t,limit;
    Mask through[64],row[64],base,graph[64],no[64];
    Mask covered=0, impossible=0;
    unordered_set<Mask> checked;

    // When two distinct frames have been reached through a ray,
    // the ray is special, so include all its incident frames.
    Mask close(Mask flags,Mask todo,Mask& marked) const {
        while (todo) {
            int j=countr_zero(todo);
            todo&=todo-1;
            Mask v=through[j],x=v&flags;
            if (popcount(x)<2) continue;
            marked|=bit(j);
            EACH(i,v&~flags) todo|=row[i];
            flags|=v;
        }
        return flags;
    }

    bool zonal(Mask marked) const {
        Mask many=0;
        EACH(i,marked) if (popcount(marked&graph[i])>=2) many|=bit(i);
        if (!many) return true; // no pole needed in the marked set
        EACH(i,marked) {
            if (no[i]&marked) continue;
            bool ok=true;
            EACH(j,many&~bit(i))
                if (popcount((marked&~bit(i))&graph[j])>=2) { ok=false; break; }
            if (ok) return true;
        }
        return false;
    }

    void visit(Mask flags, Mask seed, Mask marked, int start, int left) {
        if ((flags&base)==base) covered=seed;
        // Every configuration on <=3 vertices allowed by the
        // pair conditions embeds in at least one of the models.
        if (!impossible && popcount(marked)>=4 && checked.insert(marked).second
            && !zonal(marked) && !petersen.possible(marked,graph,no)
            && !triangle.possible(marked,graph,no)) impossible=seed;
        if (!left || (impossible && covered)) return;
        for (int j=start;j<limit;++j) {
            if (flags&bit(j)) continue;
            Mask next=marked;
            Mask enlarged=close(flags|bit(j),row[j],next);
            visit(enlarged,seed|bit(j),next,j+1,left-1);
        }
    }

    void run(bool all) {
        assert(0<t && t<=r && r<64 && 0<n && n<64);
        base=bit(t)-1;
        fill_n(row,r,Mask(0));
        for (int i=0;i<n;++i) {
            cin>>through[i];
            assert(cin && through[i]<bit(r));
            EACH(j,through[i]) row[j]|=bit(i);
        }
        for (int i=0;i<r;++i) assert(popcount(row[i])==(i<t ? 3 : 2));
        for (int i=0;i<n;++i) {
            graph[i]=0;
            EACH(j,through[i]) graph[i]|=row[j];
            graph[i]&=~bit(i);
        }
        for (int i=0;i<n;++i) {
            Mask z=graph[i];
            for (int c=0;c<2;++c) { EACH(j,z) z|=graph[j]; }
            cin>>no[i];
            assert(cin && no[i]<bit(n) && !(no[i]&(graph[i]|bit(i))));
            // Assume every geometric triple listed and no four-cycle.
            no[i]|=z&~graph[i]&~bit(i);
        }
        limit=all ? r : t;
        visit(0,0,0,0,6);
        cout<<covered<<" "<<impossible<<"\n";
    }
};

int main(int argc,char** argv) {
    assert(argc==2);
    while (true) {
        Test test;
        if (!(cin>>test.n>>test.r>>test.t)) break;
        test.run(argv[1][0]=='1');
    }
    assert(cin.eof());
}
