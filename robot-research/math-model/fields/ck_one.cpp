// A single unsupported outsider. The two cases use the same search.
// First pass with no all-supported triangle, then its complement.
// Input as for ck_boundary.cpp.
#define CK_BOUNDARY_LIBRARY
#include "ck_boundary.cpp"
#include "squared_intervals.hpp"


// Variables. Type 0 is an isolated singly supported label. Type 1
// a pair of singly supported labels. Type 2 a C singleton.
// Types 3 and 4 are a doubly supported ray with one or two mates.
// Type 5 is a double support with no mate and not a C.
struct Option {
    array<int,3> s{};
    array<V,3> p{};
};
struct Family{
 int n=0,r=0;
 d all=0, canon=0;
 Option opts[64];
 d bad[12][8]{};
 void add(int t,Option o){
   int i=n++;
   assert(i<64);
   opts[i]=o;all|=unit(i);
   if(root_mask&unit(o.s[0]))canon|=unit(i);
   for(int a=0;a<12;++a)for(m b=0;b<bit(r);++b){
    bool nope=false;
    each(j,b)if(sup[o.s[j]]&K[a])nope=true;
    if(t==2&&!(sup[o.s[0]]&K[a])&&!b)nope=true;
    if(t==1||t>=3)for(int j=1;j<r;++j)
       if(!(sup[o.s[j]]&K[a])&&!(b&(1|bit(j))))nope=true;
    if(nope)bad[a][b]|=unit(i);
   }
 }
} fam[6];
void setup(){
 for(int i=0;i<6;++i){
  auto& r=fam[i];
  r.r=i==5?1:1+(i==1)+(i>=3)+(i>=4);
  if(i<2){
    for(int p=1;p<=k;++p)r.add(i,{{p,p,0},{}});
  }else if(i==2){
    each(p,oldedge)r.add(i,{{p,0,0},{pos[p],{}, {}}});
  }else if(i==5){
    each(p,(s2&~oldedge))r.add(i,{{p,0,0},{pos[p],{}, {}}});
  }else {
    each(p,(s2&~oldedge)){
      each(v,sup[p]){
         int w=countr_zero(sup[p]^bit(v));
         V x=cross(core[v],pos[p]),y=cross(core[w],pos[p]);
         assert(signature(x)==v+1&&signature(y)==w+1);
         r.add(i,{{p,v+1,w+1},{pos[p],x,y}});
      }
    }
  }
 }
}
using Compat=array<d,64>;
map<m,Compat> tables[6][6];
bool works(int a,int b,const Option& A,const Option& B,m tag){
 int ra=fam[a].r,rb=fam[b].r;
 auto f=[&](int i,int j){return int((tag>>(2*(rb*i+j)))&3);};
 for(int i=0;i<ra;i++)for(int j=0;j<rb;j++){
   int c=f(i,j);
   if(c&&(sup[A.s[i]]&sup[B.s[j]]))return false;
   if((c&1)&&(fro[A.s[i]]&sup[B.s[j]]))return false;
 }
 auto X=A.p,Y=B.p;
 if(a<2&&b<2)return true;
 if(a<2)for(int i=0;i<ra;++i)for(int j=0;j<rb;++j)if(f(i,j)&1){
   int p=A.s[i];
   X[i]=cross(core[p-1],Y[j]);
   if(signature(X[i])!=p)return false;
   if(ra==2){
     X[1-i]=cross(core[p-1],X[i]);
     if(signature(X[1-i])!=p)return false;
   }
 }
 if(b<2)for(int j=0;j<rb;++j)for(int i=0;i<ra;++i)if(f(i,j)&1){
   int p=B.s[j];
   Y[j]=cross(core[p-1],X[i]);
   if(signature(Y[j])!=p)return false;
   if(rb==2){
     Y[1-j]=cross(core[p-1],Y[j]);
     if(signature(Y[1-j])!=p)return false;
   }
 }
 if(!X[0]||!Y[0])return true;
 for(int i=0;i<ra;++i)for(int j=0;j<rb;++j)
   if(X[i]==Y[j]||((!dot(X[i],Y[j]))!=bool(f(i,j)&1)))return false;
 return true;
}
const Compat* table(int a,int b,m tag){
 auto[it,fresh]=tables[a][b].try_emplace(tag);
 if(fresh){
   for(int i=0;i<fam[a].n;i++)for(int j=0;j<fam[b].n;j++)
    if(works(a,b,fam[a].opts[i],fam[b].opts[j],tag))it->second[i]|=unit(j);
 }
 return &it->second;
}

// At an all-supported outside triangle use the finite list from 049m.
struct Position{
    V v;
    m s;
    bool singlemate;
};
struct Tri{bool rational;Position f[3];};
Tri tf[150];
void readpos(){
 int cnt=0;
 while(cnt<150){
   int D;
   cin>>D;
   Tri& T=tf[cnt++];
   T.rational=D==1;
   int fixed=0;
   for(auto&a:T.f){
     V u,w;
     cin>>u.x>>u.y>>u.z>>w.x>>w.y>>w.z;
     assert(cin&&bool(w)==!T.rational);
     a.v=T.rational?u:V{};
     a.s=neighbours(u)&neighbours(w);
     assert(a.s);
     a.singlemate=has_single_bit(a.s);
     if(T.rational&&a.singlemate){
       V h=cross(u,core[countr_zero(a.s)]);
       if(signature(h)!=countr_zero(a.s)+1)a.singlemate=false;
     }
     if(!a.singlemate)++fixed;
   }
   assert(fixed<=1);
 }
}
struct FRel{
 d may[3]{};
 Compat pair[3][3]{};
 void build(m type,array<int,3> t){
   for(auto& T:tf){
     if(type==1&&!T.rational)continue;
     if(type==2&&T.rational)continue;
     d allow[3][3]{};
     for(int i=0;i<3;i++){
       int grp=t[i]/3,ind=t[i]%3;
       auto& r=fam[grp];
       for(int l=0;l<3;l++){
         Position v=T.f[l];
         if(grp==1&&!v.singlemate)continue;
         for(int j=0;j<r.n;j++){
           auto& op=r.opts[j];
           if(sup[op.s[ind]]!=v.s)continue;
           if(grp>=2&&op.p[ind]!=v.v)continue;
           allow[i][l]|=unit(j);
         }
       }
     }
     for(array<int,3> u={0,1,2};;){
       if(allow[0][u[0]]&&allow[1][u[1]]&&allow[2][u[2]]){
          for(int i=0;i<3;i++){
            d q=allow[i][u[i]];may[i]|=q;
            each(z,q)for(int j=0;j<3;j++)if(i!=j)
                 pair[i][j][z]|=allow[j][u[j]];
          }
       }
       if(!next_permutation(u.begin(),u.end()))break;
     }
   }
 }
};
map<pair<m,array<int,3>>,FRel> ftable;
const FRel& ft(m type,array<int,3> t){
 auto[it,fresh]=ftable.try_emplace(make_pair(type,t));
 if(fresh)it->second.build(type,t);
 return it->second;
}

struct Grouped{
    m frows[12]{};
    const Compat* triok[12][12];
    bool index_tri(int x,m force_rat,m force_irr){
       int idx[12],which[12];
       for(int i=0;i<len;i++)for(int j=0;j<fam[t[i]].r;j++)
          idx[verts[i][j]]=i,which[verts[i][j]]=j;
       for(int a=0;a<tn;a++){
          m p=triples[a];
          if(p&bit(x))continue;
          int category=(p&force_rat)?1:(p&force_irr)?2:0;
          array<int,3> tag{};
          int gr[3],b=0;
          each(i,p){
             gr[b]=idx[i];tag[b]=3*t[idx[i]]+which[i];b++;
          }
          assert(gr[0]!=gr[1]&&gr[0]!=gr[2]&&gr[1]!=gr[2]);
          auto& r=ft(category,tag);
          for(int i=0;i<3;i++){
            int u=gr[i];
            if(!(initial[u]&=r.may[i]))return false;
            for(int j=0;j<3;j++)if(i!=j){
                int v=gr[j];
                frows[u]|=bit(v);triok[u][v]=&r.pair[i][j];
            }
          }
       }
       return true;
    }

    int len=0,t[12];
    array<int,3> verts[12]{};
    const Compat* ok[12][12];
    m nbr[12]{};
    array<d,12> initial;
    vector<array<d,12>> rows;
    void add(int type,int i,int j=0,int z=0){
       t[len]=type;verts[len++]={i,j,z};
    }
    bool reduce(array<d,12>& D,m update){
       while(update){
         int i=countr_zero(update);update^=bit(i);
         each(j,frows[i]){
           d v=0;
           for(d a=D[i];a&&D[j]&~v;a&=a-1)v|=(*triok[i][j])[countr_zero(a)];
           if(D[j]&~v){
             update|=bit(j);if(!(D[j]&=v))return false;
           }
         }
         each(j,nbr[i]){
           d v=0;
           for(d a=D[i];a&&D[j]&~v;a&=a-1)v|=(*ok[i][j])[countr_zero(a)];
           if(D[j]&~v){
             update|=bit(j);if(!(D[j]&=v))return false;
           }
         }
       }
       return true;
    }
    bool verify(const array<d,12>& D){
       ++leaves;
       cosine::Mask H[31]{};
       for(int i=0;i<k;++i)H[i]=edges[i];
       for(int i=0;i<n;++i)H[k+i]=g[i]<<k;
       for(int i=0;i<len;++i){
         auto& f=fam[t[i]];
         Option a=f.opts[countr_zero(D[i])];
         for(int j=0;j<f.r;++j){
            int v=verts[i][j];
            H[k+v]|=sup[a.s[j]];
            each(z,sup[a.s[j]])H[z]|=bit(k+v);
         }
       }
       return !cosine::Test().refuted(k+n,H,1);
    }
    bool branch(array<d,12> D,m update){
       ++nodes;
       if(!reduce(D,update))return false;
       int best=100;
       const array<d,12>* row=nullptr;
       for(auto& R:rows){
         int cnt=0;
         for(int i=0;i<len;++i){
            if(!(D[i]&~R[i])){cnt=100;break;}
            if((D[i]&R[i])&&++cnt>=best)break;
         }
         if(!cnt)return false;
         if(cnt<best){best=cnt;row=&R;}
       }
       if(!row){
         int v=-1;
         for(int i=0;i<len;++i)if(!has_single_bit(D[i])&&(v<0||popcount(D[i])<popcount(D[v])))v=i;
         if(v<0)return verify(D);
         each(a,D[v]){
            D[v]=unit(a);if(branch(D,bit(v)))return true;
         }
         return false;
       }
       update=0;
       for(int i=0;i<len;++i){
          d part=D[i]&(*row)[i];
          if(!part)continue;
          d rest=D[i]^part;D[i]=part;
          update|=bit(i);
          if(branch(D,update))return true;
          D[i]=rest;
       }
       return false;
    }
    bool run(int x,m force_rat,m force_irr){
       assert(len>0);
       int best=0;
       for(int i=0;i<len;++i){
         if(t[i]==2||t[i]>t[best])best=i;
         initial[i]=fam[t[i]].all;
         for(int j=0;j<len;++j)if(i!=j){
            m tag=0;int shift=0;
            for(int z=0;z<fam[t[i]].r;++z)for(int w=0;w<fam[t[j]].r;++w){
               tag|=kind[verts[i][z]][verts[j][w]]<<shift;shift+=2;
            }
            if(tag||(t[i]>=2&&t[j]>=2)){
               nbr[i]|=bit(j);ok[i][j]=table(t[i],t[j],tag);
            }
         }
       }
       if(!index_tri(x,force_rat,force_irr))return false;
       initial[best]&=fam[t[best]].canon;
       if(!reduce(initial,bit(len)-1))return false;
       for(int j=0;j<NZ;++j){
          m ys=Zeros[j];
          m bs[12]{};
          for(int i=0;i<len;++i)
             for(int z=0;z<fam[t[i]].r;++z)if(ys&bit(verts[i][z]))bs[i]|=bit(z);
          for(int s=0;s<12;++s){
             array<d,12> r{};
             bool good=false,covered=false;
             for(int i=0;i<len;++i){
                r[i]=fam[t[i]].bad[s][bs[i]]&initial[i];
                if(initial[i]==r[i]){covered=true;break;}
                if(r[i])good=true;
             }
             if(!covered){
               if(!good)return false;
               rows.push_back(r);
             }
          }
       }
       return branch(initial,0);
    }
};


bool allthrough;
I c[14][6];
string line;
struct Mixed{
 int x; m FF, forbid;
 m rest,free_to_leave;
 m crossing[12],dd,CC,possible,mandatory;
 m pairs[12],strict[12];
 int k0;
 bool can_hit(m available,m dropped,int j=0){
  if(j==k0)return true;
  if(dropped&bit(j))return can_hit(available,dropped,j+1);
  each(u,strict[j]&available)if(can_hit(available&~g[u],dropped,j+1))return true;
  return false;
 }
 void leaf(){
  int j=k0;
  ++c[j][0];
  if(!FF&&can_hit(U&~g[x],0))return;
  ++c[j][1];
  if(!FF)for(int m0=0;m0<j;m0++)if(can_hit(U&~g[x],bit(m0)))return;
  if(FF){
   m doubled=0,all=0;
   for(int t=0;t<j;++t){doubled|=(all&pairs[t]);all|=pairs[t];}
   for(m a:solutions[12]){
    m b=a&rest; if(CC&~b) continue;
    int cost=popcount(b&free_to_leave)+popcount(b&dd&~CC)+popcount(b&free_to_leave&CC)+popcount(b&doubled&~free_to_leave);
    if(cost>2)continue;
    bool hit=true;for(int t=0;t<j;++t)if(!(a&pairs[t])){hit=false;break;}
    if(hit)return;
   }
  }
  ++c[j][2];
  m fixed=dd;for(int z=0;z<j;++z)if(pairs[z]&dd)fixed|=pairs[z];
  for(int z=0;z<tn;++z)if(!(triples[z]&bit(x)))if(popcount(triples[z]&fixed)>1)return;

  Grouped H{};
  m seen=bit(x);
  for(int l=0;l<j;++l){
    m r=pairs[l];
    if(has_single_bit(r)){
       H.add(2,countr_zero(r));
    }else if(r&dd){
       int a=countr_zero(r&dd),b=countr_zero(r&~dd);
       if(l+1<j&&(pairs[l+1]&bit(a))){
          int e=countr_zero(pairs[++l]&~dd);r|=bit(e);H.add(4,a,b,e);
       }else H.add(3,a,b);
    }else{
       int a=countr_zero(r),b=countr_zero(r^bit(a));H.add(1,a,b);
    }
    assert(!(r&seen));seen|=r;
  }
  each(i,U^seen)H.add((dd&bit(i))?5:0,i);
  nodes=0;
  m force_rat=dd;
  for(;;){
     m old=force_rat;
     each(i,force_rat)force_rat|=g[i]&rest;
     if(old==force_rat)break;
  }
  if(H.run(x,force_rat,forbid)){
    ++c[j][3];
    cerr<<"survivor "<<line<<" "<<x<<" "<<j<<" "<<nodes<<"\n";
  }
  c[j][4]+=nodes;

 }
 void match(m left){
  if(!left){leaf();return;}
  m d0=dd&left;
  int v=countr_zero(d0?d0:left);
  left^=bit(v);
  if(d0){
   if(free_to_leave&bit(v))match(left);
   if(!(g[v]&CC)){
    CC|=bit(v);strict[k0]=pairs[k0]=bit(v);++k0;
    match(left);
    --k0;CC^=bit(v);
   }
   m adj=crossing[v]&left&~dd;
   each(i,adj){
    pairs[k0]=bit(i)|bit(v);
    strict[k0++]=bit(i);
    match(left^bit(i));
    each(j,adj&(bit(i)-1)){
      pairs[k0]=bit(j)|bit(v);
      strict[k0++]=bit(j);
      match(left^bit(i)^bit(j));
      --k0;
    }
    --k0;
   }
  }else{
   if(free_to_leave&bit(v))match(left);
   each(i,crossing[v]&left){
    strict[k0]=pairs[k0]=bit(i)|bit(v);
    ++k0;
    match(left^bit(i));
    --k0;
   }
  }
 }
 void run(int u){
   x=u;k0=0;free_to_leave=U^notri;
   FF=0; m hx=0;
   for(int j=0;j<tn;++j)if(!(triples[j]&bit(x)))FF|=triples[j];else hx|=triples[j];
   if(bool(FF)==allthrough || (FF&hx))return;
   rest=U^bit(x);
   possible=rest&~g[x];
   forbid=g[x]&FF;
   bool change=true;
   while(change){
      m before=forbid;
      each(i,forbid)forbid|=g[i]&rest;
      change=forbid!=before;
   }
   possible&=~forbid;
   each(i,g[x])possible&=~g[i];
   mandatory=0;
   each(i,rest){
    if(popcount(g[i])<2)mandatory|=bit(i);
    crossing[i]=paired[i]&rest;
   }
   if(mandatory&~possible)return;
   Boundary=rest;
   if(!critical(rest))return;
   for(m a=possible;;a=(a-1)&possible){
    if(!(mandatory&~a)){
     bool valid=true;
     for(int z=0;z<tn;++z)if(popcount(triples[z]&a)>1)valid=false;
     if(valid){dd=a;CC=0;match(rest);}
    }
    if(!a)break;
   }
 }
};
int main(int argc,char** argv){
 assert(argc==2&&(string(argv[1])=="all"||string(argv[1])=="some"));
 allthrough=string(argv[1])=="all";
 init();sym();setup();readpos();
 m covered=0;
 for(m a:K)covered|=a;
 assert(covered==bit(k)-1);
 for(int i=0;i<k;++i)for(int j=0;j<k;++j){
   bool yes=false;
   for(m a:K)if(!(a&(bit(i)|bit(j))))yes=true;
   assert(yes);
 }

 int progress=0;
 while(cin>>line){
    if(++progress%2000==0)cerr<<"graphs "<<progress<<" tests "<<leaves<<endl;
    prepare(line);
    if(notri==U)continue;
    for(auto&v:solutions)v.clear();
    enum_ind(U,0);
    each(x,U^notri)if(popcount(g[x])>=3)Mixed{}.run(x);
 }
 cerr<<"graphs "<<progress<<" tests "<<leaves<<endl;
 for(int j=0;j<=11;++j)cout<<j<<" "<<c[j][0]<<" "<<c[j][1]<<" "<<c[j][2]<<" "<<c[j][3]<<" "<<c[j][4]<<"\n";
}
