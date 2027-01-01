// Included inside Chain in the measurement build only.
// Test coprimality via an affine line over the prime field with 65537 elements.
namespace Lines {
constexpr int p=65537;
using V=vector<int>;
int mul(int x,int y){return (long long)x*y%p;}
int powm(int x,int y){int r=1;for(;y;y>>=1,x=mul(x,x))if(y&1)r=mul(r,x);return r;}
void trim(V &v){while(!v.empty()&&!v.back())v.pop_back();}
V gc(V x,V y){
   while(!y.empty()){
      int inv=powm(y.back(),p-2);
      while(x.size()>=y.size()){
          int t=mul(p-x.back(),inv),r=x.size()-y.size();
          for(int i=0;i<(int)y.size();i++)x[r+i]=(x[r+i]+mul(t,y[i]))%p;
          trim(x);
      }
      swap(x,y);
   }
   return x;
}
V powers[128];
void pre(int a,int b){
  if(!powers[0].empty())return;
  for(int d=2;d*d<=p;d++)assert(p%d);
  powers[0]={1};
  for(int i=1;i<128;i++){
     V &z=powers[i];z.assign(i+1,0);
     for(int j=0;j<i;j++){
        z[j]=(z[j]+mul(b,powers[i-1][j]))%p;
        z[j+1]=(z[j+1]+mul(a,powers[i-1][j]))%p;
     }
  }
}
// Divide off a monomial and then specialize B=a*A+b. Ignore any
// polynomial for which this specialization reduces total degree.
V project(const Formula::Poly &f){
   int minx=128,miny=128,maxd=0;
   for(auto z:f){int x=z.key/128,y=z.key%128;minx=min(minx,x);miny=min(miny,y);maxd=max(maxd,x+y);}
   V r(1+maxd-minx-miny);
   for(auto z:f){
      int a=z.key/128-minx,b=z.key%128-miny,w=(z.w%p+p)%p;
      for(int j=0;j<=b;j++)r[j+a]=(r[j+a]+mul(powers[b][j],w))%p;
   }
   if(!r.back()) r.clear();
   return r;
}
int run(){
   pre(71,620);
   vector<V> list;
   for(auto &f:Formula::polys){
      V v=project(f);
      if(!v.empty())list.push_back(move(v));
   }
   if(list.size()<2)return -1;
   sort(list.begin(),list.end(),[](auto&v,auto&w){return v.size()<w.size();});
   // If the shortest-degree polynomial has no common factor with
   // the family, take a generic linear combination of the others
   // and apply the degree-product bound.
   V d=list.front();
   for(size_t i=1;i<list.size();i++){
       d=gc(d,list[i]);
       if(d.size()==1)return int((list.front().size()-1)*(list[i].size()-1));
   }
   return -1;
}
}
// Other paths generating this same closure, modulo changing each
// outside endpoint to its mate in the corresponding neighbourhood.
vector<unsigned> allseeds(Row& out){
    vector<unsigned> result;
    const auto& G=out.G;
        BITS(i,out.mask) BITS(j,out.mask&G[i]&((1u<<i)-1)){
           uint32_t a=out.mask&G[i]&~(G[j]|(1u<<j)),b=out.mask&G[j]&~(G[i]|(1u<<i));
           BITS(p,a) if(G[p]&a&((1u<<p)-1))a^=1u<<p;
           BITS(q,b) if(G[q]&b&((1u<<q)-1))b^=1u<<q;
           BITS(p,a) BITS(q,b){
               uint32_t keep=(1u<<p)|(1u<<q)|(1u<<i)|(1u<<j);
               uint32_t seen=0,todo=keep;
               while(todo){
                   int u=__builtin_ctz(todo);
                   todo&=todo-1;
                   todo|=out.mask&G[u]&seen&~keep;
                   seen|=G[u];keep|=todo;
               }
               if(keep==out.mask)result.push_back(p|(i<<5)|(j<<10)|(q<<15));
           }
        }
    return result;
}
void refine(Row& node,int k,long long* bins){
    // Establish a quantitative bound even when no contradiction is found.
    if(k<2)return;
    ++bins[14];
    int best=Lines::run();
    bins[15]+=best>0;
    auto paths=allseeds(node);
    auto start=node.sel;
    assert(find(paths.begin(),paths.end(),start)!=paths.end());
    int tried=0;
    for(auto sel:paths){
        if(sel==start)continue;
        if(++tried>40)break;
        node.sel=sel;
        int code=Formula::check(node);
        if(code==1||code==2){++bins[16];return;}
        int bound=Lines::run();
        if(bound>0 && (best<1 || bound<best))best=bound;
    }
    if(best<1)return;
    ++bins[17];
    int index=18;
    for(int lim:{1,4,8,16,32,64,100})bins[index++]+=best<=lim;
}
