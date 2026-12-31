// 057zzaf. Include after the graph definitions of degree_four.cpp.
// Assign a sign to every two-edge path, reversing it on reversal.
// The signs of the endpoint dot products agree across three-edge paths.
struct Linear{
  unsigned basis[25][25]{};
  int m=1;
  struct Matrix{
     using Row=array<uint64_t,5>;
     Row table[320];
     bool used[320]{};
     bool insert(int a,int b,int c,int d,int f){
         Row r{};
         for(int i:{a,b,c,d})r[i>>6]^=uint64_t(1)<<(i&63);
         r[0]^=f;
         for(int z=4;z>=0;--z)while(r[z]){
             int e=64*z+63-__builtin_clzll(r[z]);
             if(!e)return false;
             if(!used[e]){used[e]=true;table[e]=r;return true;}
             for(int j=0;j<=z;j++)r[j]^=table[e][j];
         }
         return true;
     }
  } sys;
  bool reduce(const Graph& g,int n){
     for(int x=0;x<n;x++)for(Mask a=g[x];a;a&=a-1)for(Mask b=a&(a-1);b;b&=b-1){
         int i=first(a),j=first(b);
         assert(!basis[i][j]&&m<320);basis[i][j]=basis[j][i]=m++;
     }
     struct Eq{unsigned short a,b,f;} e[25][25]{};
     for(int x=0;x<n;x++)for(Mask y0=g[x]&(bit(x)-1);y0;y0&=y0-1){
        int y=first(y0);
        for(Mask i=g[x]&~bit(y);i;i&=i-1){
          int z=first(i);
          for(Mask j=g[y]&~bit(x);j;j&=j-1){
             int w=first(j);
             int a=basis[z][y],b=basis[x][w],f=(z>y)^(x>w);
             auto &t=e[min(z,w)][max(z,w)];
             if(z==w||t.a){
                 if(!sys.insert(a,b,t.a,t.b,t.f^f))return false;
             }else { t.a=a;t.b=b;t.f=f; }
          }
        }
     }
     return true;
  }
};
