// count.cpp : rigid by counting?  g++ -O2 -std=c++20 -o count count.cpp;  ./count NAME < graphs.g6
// Every ray has 2 freedoms, every right angle takes away at most one, turning the whole takes 3: the (2,3) pebble game.
// Prints the freedoms left, the right angles beyond the count, and for graphs with freedom the largest rigid part.
#include <bits/stdc++.h>
using namespace std;
struct P{int n;vector<vector<int>>o;vector<int>peb;P(int n):n(n),o(n),peb(n,2){}
 bool find(int v,vector<char>&s,vector<int>&pr){s[v]=1;for(int w:o[v])if(!s[w]){pr[w]=v;if(peb[w]>0){int x=w;peb[w]--;while(pr[x]!=-1){int y=pr[x];auto&L=o[y];L.erase(std::find(L.begin(),L.end(),x));o[x].push_back(y);x=y;}peb[x]++;return true;}if(find(w,s,pr))return true;}return false;}
 bool get(int v,int hold){vector<char>s(n,0);vector<int>pr(n,-1);s[hold]=1;return find(v,s,pr);}
 bool ind(int u,int v){while(peb[u]<2)if(!get(u,v))break;while(peb[v]<2)if(!get(v,u))break;while(peb[u]<2)if(!get(u,v))break;return peb[u]+peb[v]>=4;}
 bool add(int u,int v){if(!ind(u,v))return false;peb[u]--;o[u].push_back(v);return true;}};
int main(int c,char**a){string l;map<int,long>F,Ov,Big,Out;map<string,long>Mv;long N=0;while(getline(cin,l)){string s=l.substr(0,l.find(' '));int n=s[0]-63;if((int)s.size()!=1+(n*(n-1)/2+5)/6)continue;vector<vector<char>>A(n,vector<char>(n,0));vector<pair<int,int>>E;int p=0;for(int j=0;j<n;j++)for(int i=0;i<j;i++,p++)if((s[1+p/6]-63)>>(5-p%6)&1){A[i][j]=A[j][i]=1;E.push_back({i,j});}
 P g(n);int r=0;for(auto[u,v]:E)r+=g.add(u,v);int f=2*n-3-r;N++;F[f]++;Ov[(int)E.size()-r]++;if(!f)continue;
 vector<vector<char>>D(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int j=0;j<i;j++)D[i][j]=D[j][i]=!g.ind(i,j);
 vector<int>best;for(auto[u,v]:E){vector<int>S{u,v};for(int w=0;w<n;w++)if(w!=u&&w!=v&&D[u][w]&&D[v][w])S.push_back(w);if(S.size()>best.size())best=S;}
 Big[best.size()]++;vector<char>in(n,0);for(int x:best)in[x]=1;vector<int>R;for(int v=0;v<n;v++)if(!in[v])R.push_back(v);int lb=0;vector<char>us(n,0);for(int i:R)for(int j:R)for(int k:R)if(i<j&&j<k&&A[i][j]&&A[i][k]&&A[j][k])lb++,us[i]=us[j]=us[k]=1;int rest=0;for(int v:R)rest+=!us[v];Mv[to_string(f)+" free: rigid part "+to_string(best.size())+", outside "+to_string(lb)+" bases + "+to_string(rest)+" rays"]++;}
 printf("== %s: %ld graphs\n  freedoms left:",a[1],N);for(auto&[k,v]:F)printf(" %d:%ld",k,v);printf("\n  pairs too many:");for(auto&[k,v]:Ov)printf(" %d:%ld",k,v);puts("");vector<pair<long,string>>L;for(auto&[k,v]:Mv)L.push_back({-v,k});sort(L.begin(),L.end());for(size_t i=0;i<L.size()&&i<7;i++)printf("  %ld x %s\n",-L[i].first,L[i].second.c_str());}
