/* 107zt and 107zu. Optional nauty geng -DPRUNE=small_alpha.
   geng adds vertices in index order. Reject a new independent
   set larger than ALPHA or a vertex lying in more than TAU triangles.
   The command lines always use -f, so neighbours of a vertex induce
   disjoint edges and isolated vertices. */
#ifdef DOUBLES
#define ALPHA 5
#define TAU 2
#else
#define ALPHA 6
#define TAU 1
#endif
#define ONE_WORD_SETS
#include "gtools.h"

static int has_independent(graph *g,setword choices,int need){
    if(!need)return 1;
    while(POPCOUNT(choices)>=need){
        int i=FIRSTBITNZ(choices);
        choices &= ~bit[i];
        if(has_independent(g,choices&~g[i],need-1))return 1;
    }
    return 0;
}

int small_alpha(graph *g,int n,int maxn){
    setword neighbors=g[n-1];
    int count=0;
    for(setword t=neighbors;t;){
        int v=FIRSTBITNZ(t);
        t &= ~bit[v];
        if(g[v]&neighbors){
            if(++count>2*TAU)return 1;
            int k=0;
            for(setword s=g[v];s;){
                int u=FIRSTBITNZ(s);
                s &= ~bit[u];
                if((g[u]&g[v])&&++k>2*TAU)return 1;
            }
        }
    }
    setword all=0;
    for(int i=0;i<n-1;i++)all |= bit[i];
    return has_independent(g,all&~neighbors,ALPHA);
}
