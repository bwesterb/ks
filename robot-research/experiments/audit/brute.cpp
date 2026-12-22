// filter graph6 graphs: every vertex in a triangle; prints g6 + invariants: min |T| over 010-colourings (99 none), T, E', S2
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;
int main(){string s;while(getline(cin,s)){int n=s[0]-63;vector<u>a(n,0);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){a[i]|=1u<<j;a[j]|=1u<<i;}
 vector<u>tr;u cov=0;int m=0;for(int i=0;i<n;i++){m+=__builtin_popcount(a[i]);for(int j=i+1;j<n;j++)if(a[i]>>j&1)for(int l=j+1;l<n;l++)if((a[i]&a[j])>>l&1){tr.push_back(1u<<i|1u<<j|1u<<l);cov|=tr.back();}}
 m/=2;if(cov!=(n==32?~0u:(1u<<n)-1))continue;
 // plain recursion over vertices: v coloured 1 or 0
 int best=99;function<void(int,u,int)>rec=[&](int v,u S,int c){if(c>=best)return;for(u t:tr)if((t>>v)==0&&!(t&S))return; if(v==n){best=c;return;} if(!(a[v]&S))rec(v+1,S|1u<<v,c+1);rec(v+1,S,c);};
 rec(0,0,0);int S2=0;for(int v=0;v<n;v++){int d=0;for(u t:tr)d+=t>>v&1;if(d>=2)S2+=d;}
 printf("%s %d %zu %d %d\n",s.c_str(),best,tr.size(),m-3*(int)tr.size(),S2);}}
