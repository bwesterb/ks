// The searches behind the tables.  Called by tables.py:
//   search seven PATTERNS OUT       seven bases, only the pair 5, 6 without contact; PATTERNS: the 19 known tables, 49 characters a line
//   search extend N PATTERNS OUT    base N-1 added to each table of N-1 bases, without contact to at most two of them
// A line of OUT: name, number of the table, tree.  Trees: z = not needed (another order), (c w) certificate, (n i j ...) nine cases for the slots of
// the pair i, j, (r k g a) = root k of this file in the order g, a of bases and rays, (f k g a) = known table k, (x) = a table
// for which this program has no exact certificate: tables.py finds one or stops.
#include "certs.h"
using namespace std;
Tab sub(const Tab&t,const VI&B){Tab r(B.size(),VI(B.size(),-1));for(size_t i=0;i<B.size();i++)for(size_t j=0;j<B.size();j++)if(i!=j)r[i][j]=t[B[i]][B[j]];return r;}
string str(const Tab&t){string s;for(size_t i=0;i<t.size();i++)for(size_t j=0;j<t.size();j++)s+=i==j?'-':t[i][j]==3?'.':t[i][j]<0?'?':char('0'+t[i][j]);return s;}
int n;vector<vector<char>>ms;vector<pair<int,int>>P;FE F;CE C;FILE*fo;long nR=0,nD=0,nN=0,nF=0,nX=0;
[[noreturn]] void die(const string&s){fprintf(stderr,"search: %s\n",s.c_str());exit(1);}
// the rules for triangles and cycles of four after the pair i, j is set
bool rules(const Tab&t,int i,int j){ // new pair (i,j) assigned, slots u,v : triangle and square rules
  auto K=[&](int a,int b){return a!=b&&t[a][b]>=0&&t[a][b]<3;};int u=t[i][j],v=t[j][i];
  for(int k=0;k<n;k++)if(k!=i&&k!=j&&K(i,k)&&K(j,k)&&(t[i][k]==u)+(t[j][k]==v)+(t[k][i]==t[k][j])>1)return false;
  for(int k=0;k<n;k++)if(k!=i&&k!=j&&K(j,k)&&t[j][k]==v)for(int l=0;l<n;l++)if(l!=i&&l!=j&&l!=k&&K(k,l)&&K(l,i)&&t[k][l]==t[k][j]&&t[l][i]==t[l][k]&&t[i][l]==u)return false;return true;}
// the bases 0-4 and those with a contact
VI begun(const Tab&t0){VI B;for(int i=0;i<n;i++){bool k=i<5;for(int j=0;j<n;j++)if(i!=j&&t0[i][j]>=0&&t0[i][j]<3)k=true;if(k)B.push_back(i);}return B;}
// is there a certificate?  (logarithms count only if an exact certificate is found)
bool dead_(const Tab&t0){VI B=begun(t0);Tab t=sub(t0,B);F.build(t);if(F.signs())return true;if(!F.logs())return false;C.mp=B;C.build(t);Big q;return C.E(F,q,3)||C.E(F,q,12);}
string dec3(int k,int a,int b,int c,int d){Big o;o.put(k,2);o.put(a,4);o.put(b,4);o.put(c,4);o.put(d,4);return o.hex();}
string rcert(const Tab&t,int i,int j){auto K=[&](int a,int b){return a!=b&&t[a][b]>=0&&t[a][b]<3;};int u=t[i][j],v=t[j][i];
  for(int k=0;k<n;k++)if(k!=i&&k!=j&&K(i,k)&&K(j,k)){bool a=t[i][k]==u,b=t[j][k]==v,c=t[k][i]==t[k][j];if(a&&b)return dec3(2,i,j,k,0);if(a&&c)return dec3(2,i,k,j,0);if(b&&c)return dec3(2,j,k,i,0);}
  for(int k=0;k<n;k++)if(k!=i&&k!=j&&K(j,k)&&t[j][k]==v)for(int l=0;l<n;l++)if(l!=i&&l!=j&&l!=k&&K(k,l)&&K(l,i)&&t[k][l]==t[k][j]&&t[l][i]==t[l][k]&&t[i][l]==u)return dec3(3,i,j,k,l);return "";}
string cert(const Tab&t0,int i,int j){string s=rcert(t0,i,j);if(s!=""){nR++;return s;}
  VI B=begun(t0);Tab t=sub(t0,B);C.mp=B;C.build(t);Big o;if(C.X(o,12))return o.hex();F.build(t);if(F.logs())for(int k:{6,12,50}){Big q;if(C.E(F,q,k))return q.hex();}nX++;return "x";}
string leaf(const string&c){return c=="x"?"(x)":"(c "+c+")";}
string num(const Tab&t){Big o;for(int i=0;i<9;i++)for(int j=0;j<9;j++)o.put(i<n&&j<n&&i!=j&&t[i][j]>=0?t[i][j]+1:0,3);return o.hex();}
// complete fives (bases 0-4) as roots; from each root the pair with the fewest open cases next; a table that contains a finished root is closed by it
void seven(const char*pats,const char*file){n=7;ms.assign(n,vector<char>(n));ms[5][6]=ms[6][5]=1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!ms[i][j])P.push_back({i,j});
  vector<VI>A0,Au;map<VI,VI>pl;{VI p(n);iota(p.begin(),p.end(),0);do{bool ok=true;for(int i=0;i<n&&ok;i++)for(int j=0;j<i;j++)if(ms[i][j]!=ms[p[i]][p[j]]){ok=false;break;}if(!ok)continue;Au.push_back(p);VI q(p.begin(),p.begin()+5),z=q;sort(z.begin(),z.end());if(z==VI({0,1,2,3,4}))A0.push_back(q);if(!pl.count(z))pl[z]=q;}while(next_permutation(p.begin(),p.end()));}
  auto key=[&](const Tab&t,const VI&q){string s;for(int i=0;i<5;i++){int lab[3]={-1,-1,-1},z=0;for(int j=0;j<5;j++)if(i!=j){int v=t[q[i]][q[j]];if(v<0)return string();int&w=lab[v];if(w<0)w=z++;s+=char('0'+w);}}return s;};
  auto ikey=[&](const string&s){Tab t(n,VI(n,-1));int k=0;for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j)t[i][j]=s[k++]-'0';for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ms[i][j])t[i][j]=3;return t;};
  vector<string>ty;set<string>dead;
  map<string,int>rn;vector<string>dl;fo=fopen(file,"w");if(!fo)die("cannot write");bool ct=false;
  auto deadleaf=[&](const Tab&t)->string{for(auto&p:Au){VI q(p.begin(),p.begin()+5);string k=key(t,q);if(k==""||!rn.count(k))continue;Tab r=ikey(k);Big bg,bt;for(int i=0;i<n;i++)bg.put(p[i],4);
      for(int i=0;i<n;i++){int lab[3]={-1,-1,-1};if(i<5)for(int j=0;j<5;j++)if(i!=j)lab[r[i][j]]=t[p[i]][p[j]];for(int z=0;z<3;z++)if(lab[z]<0)for(int w=0;w<3;w++)if(w!=lab[0]&&w!=lab[1]&&w!=lab[2]){lab[z]=w;break;}int code=2*lab[0]+(lab[1]>lab[2]?1:0);bt.put(code,3);}
      nD++;return "(r "+to_string(rn[k])+" "+bg.hex()+" "+bt.hex()+")";}return "";};
  // known patterns (n*n characters each): leaf (f m g a): pattern m in the order g, a
  vector<string>PT;{ifstream f(pats);string z;while(f>>z)PT.push_back(z);}vector<char>hit(PT.size());
  auto fullleaf=[&](const Tab&t)->string{for(size_t m=0;m<PT.size();m++){const char*FP=PT[m].c_str();int p[9],lab[9][3];bool us[9]={0};string res;function<bool(int)>go=[&](int d)->bool{if(d==n){Big bg,bt;for(int i=0;i<n;i++)bg.put(p[i],4);for(int i=0;i<n;i++){int*l=lab[i];for(int z=0;z<3;z++)if(l[z]<0)for(int w=0;w<3;w++)if(w!=l[0]&&w!=l[1]&&w!=l[2]){l[z]=w;break;}bt.put(2*l[0]+(l[1]>l[2]?1:0),3);}hit[m]=1;nF++;res="(f "+to_string(m)+" "+bg.hex()+" "+bt.hex()+")";return true;}
      for(int b=0;b<n;b++)if(!us[b]){int sv[9][3];memcpy(sv,lab,sizeof sv);p[d]=b;for(int z=0;z<3;z++)lab[d][z]=-1;bool ok=true;auto bd=[&](int i,int x,int y){if(lab[i][x]>=0)return lab[i][x]==y;for(int z=0;z<3;z++)if(lab[i][z]==y)return false;lab[i][x]=y;return true;};
        for(int e=0;e<d&&ok;e++){if(ms[d][e]!=ms[b][p[e]]){ok=false;break;}char x=FP[n*d+e],y=FP[n*e+d];int u=t[b][p[e]],v=t[p[e]][b];if((x=='.')!=(u==3))ok=false;else if(x!='.')ok=bd(d,x-'0',u)&&bd(e,y-'0',v);}
        if(ok){us[b]=true;if(go(d+1))return true;us[b]=false;}memcpy(lab,sv,sizeof sv);}return false;};if(go(0))return res;}nX++;return "(x)";};
  // all fives: first (ct = false) to list the roots, at the end (ct = true) to write the tree that shows the list is complete
  set<string>sn;string tout;Tab t(n,VI(n,-1));for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ms[i][j])t[i][j]=3;vector<pair<int,int>>O;for(int j=1;j<5;j++)for(int i=0;i<j;i++)O.push_back({i,j});
    function<void(size_t)>top=[&](size_t d){if(d==O.size()){if(!ct){string k=key(t,{0,1,2,3,4});if(!sn.count(k)){ty.push_back(k);Tab u=ikey(k);for(auto&g:A0)sn.insert(key(u,g));}return;}string s=deadleaf(t);if(s=="")die("no root for "+str(t));tout+=s;return;}auto[i,j]=O[d];int us[9]={0};for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y&&t[x][y]>=0&&t[x][y]<3)us[x]|=1<<t[x][y];auto cn=[&](int i,int u){if(us[i]>>u&1)return true;for(int w=0;w<u;w++)if(!(us[i]>>w&1))return false;return true;};
      if(ct)tout+="(n "+to_string(i)+" "+to_string(j);for(int o=0;o<9;o++){int u=o/3,v=o%3;if(!cn(i,u)||!cn(j,v)){if(ct)tout+=" z";continue;}if(ct)tout+=" ";t[i][j]=u;t[j][i]=v;if(!rules(t,i,j)||dead_(t)){if(ct)tout+=leaf(cert(t,i,j));}else top(d+1);t[i][j]=t[j][i]=-1;}if(ct)tout+=")";};
  top(0);fprintf(stderr,"%zu complete fives\n",ty.size());
  typedef vector<int> Op;
  for(auto&r:ty){if(dead.count(r))continue;Tab t=ikey(r);
      function<void(Op,string&)>go=[&](Op op,string&out){
        for(auto&q:pl)if(q.second!=VI({0,1,2,3,4})){string k=key(t,q.second);if(k!=""&&dead.count(k)){string z=deadleaf(t);if(z=="")die("no root");out+=z;return;}}
        int used[9]={0};VI dg(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&t[i][j]>=0&&t[i][j]<3){used[i]|=1<<t[i][j];dg[i]++;}
        int act=-1;/* a base that is begun but not finished comes first */ for(int d=5;d<n;d++)if(dg[d]>0)for(int e=0;e<d;e++)if(t[d][e]<0&&(e<5||dg[e]>0))act=d;
        int best=-1,bc=99;bool any=false; for(size_t p=0;p<P.size();p++){auto[i,j]=P[p];if(t[i][j]>=0)continue;any=true; bool fi=dg[i]>0,fj=dg[j]>0;if(!fi)continue;if(act>=0?!(fi&&fj):false)continue; int cnt=0;
          auto fr=[&](int i,int u){return !(used[i]>>u&1);};auto cn=[&](int i,int u){if(!fr(i,u))return true;for(int w=0;w<u;w++)if(fr(i,w))return false;return true;};
          for(int o=0;o<9;o++)if(op[p]>>o&1){int u=o/3,v=o%3;if(!cn(i,u)||!cn(j,v))continue;t[i][j]=u;t[j][i]=v;bool bad=!rules(t,i,j);if(!bad)bad=dead_(t);t[i][j]=t[j][i]=-1;
            if(bad){for(int u2=0;u2<3;u2++)if(u2==u||(fr(i,u)&&fr(i,u2)))for(int v2=0;v2<3;v2++)if(v2==v||(fr(j,v)&&fr(j,v2)))op[p]&=~(1<<(3*u2+v2));}else cnt++;}
          if(cnt<bc){bc=cnt;best=p;if(!cnt)break;}}
        if(best<0){if(any)die("no pair left");out+=fullleaf(t);return;}
        auto[i,j]=P[best];auto fr=[&](int i,int u){return !(used[i]>>u&1);};auto cn=[&](int i,int u){if(!fr(i,u))return true;for(int w=0;w<u;w++)if(fr(i,w))return false;return true;};
        nN++;out+="(n "+to_string(i)+" "+to_string(j);
        for(int o=0;o<9;o++){int u=o/3,v=o%3;if(!cn(i,u)||!cn(j,v)){out+=" z";continue;}out+=" ";t[i][j]=u;t[j][i]=v;if(op[best]>>o&1){Op q=op;q[best]=0;go(q,out);}else{out+=leaf(cert(t,i,j));}t[i][j]=t[j][i]=-1;}
        out+=")";};
      string out;go(Op(P.size(),511),out);fprintf(fo,"%s %s %s\n",r.c_str(),num(ikey(r)).c_str(),out.c_str());rn[r]=dl.size();dl.push_back(r);
      for(auto&g:A0)dead.insert(key(ikey(r),g));if(dl.size()%10==0)fprintf(stderr,"  %zu of %zu\n",dl.size(),ty.size());}
  ct=true;top(0);fprintf(fo,"TOP %s %s\n",num(t).c_str(),tout.c_str());long u=count(hit.begin(),hit.end(),1);
  printf("fives %zu roots %zu nodes %ld known %ld of %zu leaves %ld old %ld open %ld ",ty.size(),dl.size(),nN,u,PT.size(),nF,nD,nX);
}
// one more base m = N-1, without contact exactly to the bases in the set s
void extend(int N,const char*pfile,const char*file){int m=N-1;vector<string>pats;{ifstream f(pfile);string z;while(f>>z)pats.push_back(z);}n=N;ms.assign(n,vector<char>(n));fo=fopen(file,"w");if(!fo)die("cannot write");for(size_t pi=0;pi<pats.size();pi++){const char*FP=pats[pi].c_str();Tab t0(n,VI(n,-1));for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j)t0[i][j]=FP[m*i+j]=='.'?3:FP[m*i+j]-'0';
  for(int s=0;s<1<<m;s++)if(__builtin_popcount(s)<=2){Tab t=t0;for(int k=0;k<m;k++)if(s>>k&1)t[k][m]=t[m][k]=3;string out;
    function<void()>go=[&](){nN++;int us=0;for(int k=0;k<m;k++)if(t[m][k]>=0&&t[m][k]<3)us|=1<<t[m][k];int uk[9]={0};for(int k=0;k<m;k++)for(int j=0;j<n;j++)if(j!=k&&t[k][j]>=0&&t[k][j]<3)uk[k]|=1<<t[k][j];
      auto cn=[&](int q,int u){if(q>>u&1)return true;for(int w=0;w<u;w++)if(!(q>>w&1))return false;return true;};int best=-1,bc=99,bo=0;
      for(int k=0;k<m;k++)if(t[k][m]<0){int cnt=0,op=0;for(int o=0;o<9;o++){int u=o/3,v=o%3;if(!cn(uk[k],u)||!cn(us,v))continue;t[k][m]=u;t[m][k]=v;bool bad=!rules(t,k,m)||dead_(t);if(!bad){cnt++;op|=1<<o;}t[k][m]=t[m][k]=-1;}if(cnt<bc){bc=cnt;best=k;bo=op;}}
      if(best<0){nX++;out+="(x)";return;}int k=best;out+="(n "+to_string(k)+" "+to_string(m);for(int o=0;o<9;o++){int u=o/3,v=o%3;if(!cn(uk[k],u)||!cn(us,v)){out+=" z";continue;}out+=" ";t[k][m]=u;t[m][k]=v;if(bo>>o&1)go();else{out+=leaf(cert(t,k,m));}t[k][m]=t[m][k]=-1;}out+=")";};
    go();fprintf(fo,"%zu_%d %s %s\n",pi,s,num(t).c_str(),out.c_str());}}
  printf("patterns %zu nodes %ld open %ld ",pats.size(),nN,nX);}
int main(int c,char**a){string k=c>1?a[1]:"";if(k=="seven"&&c==4)seven(a[2],a[3]);else if(k=="extend"&&c==5)extend(atoi(a[2]),a[3],a[4]);else die("see the first lines of search.cpp");
  if(fclose(fo))die("cannot write");printf("rules %ld signs %ld steps %ld logs %ld steps %ld\n",nR,C.nX,C.sX,C.nE,C.sE);}
