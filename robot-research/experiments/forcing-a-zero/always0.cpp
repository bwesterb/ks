// always0 SEED TRIES SECONDS NAME < graph6 : least number of bases found (random deletion, so an upper bound) in which a ray v is always 0
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; int n; vector<U>A; vector<vector<int>>T; mt19937 r;
inline U b(int i){return (U)1<<i;}
bool sol(const vector<int>&S,U one,U zero){ vector<int>L(S);
 for(;;){bool ch=false;size_t k=0;for(int t:L){int c=0,x=-1;bool h=false;for(int v:T[t]){if(one&b(v)){h=true;break;}if(!(zero&b(v)))c++,x=v;}if(h)continue;if(!c)return false;if(c==1){if(A[x]&one)return false;one|=b(x);zero|=A[x];ch=true;continue;}L[k++]=t;}L.resize(k);if(!ch)break;}
 if(L.empty())return true;int best=L[0],bc=9;for(int t:L){int c=0;for(int v:T[t])c+=!(zero&b(v));if(c<bc)bc=c,best=t;}
 for(int v:T[best])if(!(zero&b(v))){if(sol(L,one|b(v),zero|A[v]))return true;zero|=b(v);}return false;}
int main(int c,char**a){int sd=atoi(a[1]),tries=atoi(a[2]);double lim=atof(a[3]);r.seed(sd);string s;map<int,long>H;long q=0,rays=0;auto t0=time(0);int low=99;string ls;int lv=0;
 while(getline(cin,s)&&time(0)-t0<lim){s=s.substr(0,s.find(' '));int p=0;if(s[0]==126){n=(s[1]-63)*4096+(s[2]-63)*64+s[3]-63;s=s.substr(4);}else{n=s[0]-63;s=s.substr(1);}if(n>126)continue;q++;A.assign(n,0);T.clear();
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,p++)if((s[p/6]-63)>>(5-p%6)&1){A[i]|=b(j);A[j]|=b(i);}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i]&b(j))for(int k=j+1;k<n;k++)if((A[i]&A[j])&b(k))T.push_back({i,j,k});
  int gb=99;for(int v=0;v<n;v++){vector<int>F;for(int t=0;t<(int)T.size();t++)if(T[t][0]!=v&&T[t][1]!=v&&T[t][2]!=v)F.push_back(t);if(sol(F,b(v),A[v]))continue;rays++;
   for(int k=0;k<tries;k++){vector<int>S(F);shuffle(S.begin(),S.end(),r);for(size_t i=0;i<S.size();){vector<int>X(S);X.erase(X.begin()+i);if(!sol(X,b(v),A[v]))S=X;else i++;}
    if((int)S.size()<gb)gb=S.size();if(gb<low){low=gb;lv=v;ls=a[4];}}}
  H[gb]++;}
 printf("%s graphs %ld, rays %ld, least bases per graph:",a[4],q,rays);for(auto[k,v]:H)printf(" %d:%ld",k,v);puts("");}
