// forced.cpp : reads graphs (graph6, up to 20 vertices); prints those in which some vertex is never 0 or never 1, or two vertices are never both 0
//   geng -cfd2 16 29:60 | ./forced      forced-graphs.g6: the 2611 graphs on 14 to 16 vertices that are also rigid by count (count.cpp)
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int main(){string s;long N=0,F=0;while(getline(cin,s)){N++;int n=s[0]-63;U A[20]={};int p=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,p++)if((s[1+p/6]-63)>>(5-p%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}
 vector<U>T;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i]>>j&1)for(int k=j+1;k<n;k++)if((A[i]&A[j])>>k&1)T.push_back(1u<<i|1u<<j|1u<<k);
 U one=0,z[20];memset(z,0,sizeof z);U all=(1u<<n)-1;bool col=false; // z[v]: vertices that are 0 together with v
 function<void(int,U,U)>go=[&](int v,U c,U bad){if(v==n){for(U t:T)if(!(t&c))return;col=true;one|=c;U o=all&~c;for(U r=o;r;r&=r-1)z[__builtin_ctz(r)]|=o;return;}
  U done=(1u<<v)-1;for(U t:T)if(!(t&~done)&&!(t&c))return;go(v+1,c,bad);if(!(bad>>v&1))go(v+1,c|1u<<v,bad|A[v]);};go(0,0,0);
 bool b=!col||one!=all;for(int v=0;v<n;v++)if(z[v]!=all)b=true;if(b){F++;puts(s.c_str());}}fprintf(stderr,"graphs %ld flagged %ld\n",N,F);}
