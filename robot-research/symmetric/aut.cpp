// reads graph6, prints "<group size> <g6>"
#define WORDSIZE 64
#define MAXN WORDSIZE
#include <nauty/nauty.h>
#include <cstdio>
#include <cstring>
int main(){ char line[1024];
 while (fgets(line,sizeof line,stdin)) { char*q=line; int n=*q++-63; graph g[MAXN]; EMPTYGRAPH(g,1,n); int k=0,x=0;
  for (int j=1;j<n;j++) for(int i=0;i<j;i++){ if(!k){x=*q++-63;k=6;} if(x>>--k&1) ADDONEEDGE(g,i,j,1);} 
  int lab[MAXN],ptn[MAXN],orbits[MAXN]; static DEFAULTOPTIONS_GRAPH(o); statsblk st; densenauty(g,lab,ptn,orbits,&o,&st,1,n,NULL);
  line[strcspn(line,"\n")]=0; printf("%.0f %s\n", st.grpsize1*__builtin_pow(10,st.grpsize2), line);} }
