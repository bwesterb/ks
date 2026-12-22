// stdin: graph6 (n <= 16).  stdout: those that are not 010-colourable and edge-critical
// (removing any edge makes them colourable).  Colouring: independent set meeting every triangle.
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
int n; unsigned adj[16];
bool col(){
  vector<unsigned> T;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(adj[a]>>b&1)for(int c=b+1;c<n;c++)if((adj[a]>>c&1)&&(adj[b]>>c&1))T.push_back(1u<<a|1u<<b|1u<<c);
  for(unsigned S=0;S<(1u<<n);S++){
    bool ok=true;
    for(int v=0;v<n&&ok;v++)if((S>>v&1)&&(adj[v]&S))ok=false;
    for(size_t i=0;i<T.size()&&ok;i++)if(!(T[i]&S))ok=false;
    if(ok)return true;
  }
  return false;
}
int main(){
  char s[256];
  while(fgets(s,256,stdin)){
    n=s[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}
    if(col())continue;
    bool crit=true;
    for(int a=0;a<n&&crit;a++)for(int b=a+1;b<n&&crit;b++)if(adj[a]>>b&1){
      adj[a]^=1u<<b;adj[b]^=1u<<a; if(!col())crit=false; adj[a]^=1u<<b;adj[b]^=1u<<a;}
    if(crit)fputs(s,stdout);
  }
}
