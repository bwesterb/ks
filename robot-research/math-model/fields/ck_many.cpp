// Two to five unsupported outsiders, see 049q.
// Input as for ck_one.cpp. The argument counts unsupported vertices.
#if defined(__AVX512F__)
#include <immintrin.h>
#endif
#define CK_BOUNDARY_LIBRARY
#include "ck_boundary.cpp"
#include "squared_intervals.hpp"


// Variables. Type 0 is an isolated singly supported label. Type 1
// a pair of singly supported labels. Type 2 a C singleton.
// Types 3 and 4 are a doubly supported ray with one or two mates.
// Type 5 is a free variable at an outside triangle.
struct Option {
    array<int,3> s{};
    array<V,3> p{};
};
struct Family{
 int n=0,r=0;
 d all=0, canon=0;
 Option opts[64];
 d bad[12][8]{};d code[3][64]{};
 void add(int t,Option o){
   int i=n++;
   assert(i<64);
   for(int j=0;j<r;++j)code[j][o.s[j]]|=unit(i);
   opts[i]=o;all|=unit(i);
   if(root_mask&unit(o.s[0]))canon|=unit(i);
   for(int a=0;a<12;++a)for(m b=0;b<bit(r);++b){
    bool nope=false;
    each(j,b)if(sup[o.s[j]]&K[a])nope=true;
    if((t==2||(t==5&&(oldedge&unit(o.s[0]))))&&!(sup[o.s[0]]&K[a])&&!b)nope=true;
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
    for(int p=1;p<64;++p)r.add(i,{{p,0,0},{pos[p],{}, {}}});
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
 auto f=[&](int i,int j){return int((tag>>(3*(rb*i+j)))&3);};
 for(int i=0;i<ra;i++)for(int j=0;j<rb;j++){
   int c=f(i,j);
   if(c&&(sup[A.s[i]]&sup[B.s[j]]))return false;
   if((c&1)&&(fro[A.s[i]]&sup[B.s[j]]))return false;
 }
 auto X=A.p,Y=B.p;
 if(!A.p[0]&&!B.p[0])return true;
 if(!A.p[0])for(int i=0;i<ra;++i)for(int j=0;j<rb;++j)if(f(i,j)&1){
   int p=A.s[i];
   X[i]=cross(core[p-1],Y[j]);
   if(signature(X[i])!=p)return false;
   if(ra==2){
     X[1-i]=cross(core[p-1],X[i]);
     if(signature(X[1-i])!=p)return false;
   }
 }
 if(!B.p[0])for(int j=0;j<rb;++j)for(int i=0;i<ra;++i)if(f(i,j)&1){
   int p=B.s[j];
   Y[j]=cross(core[p-1],X[i]);
   if(signature(Y[j])!=p)return false;
   if(rb==2){
     Y[1-j]=cross(core[p-1],Y[j]);
     if(signature(Y[1-j])!=p)return false;
   }
 }
 if(!X[0]||!Y[0])return true;
 for(int i=0;i<ra;++i)for(int j=0;j<rb;++j){
   if(X[i]==Y[j]||((!dot(X[i],Y[j]))!=bool(f(i,j)&1)))return false;
   if(f(i,j)&2){
     bool un=(tag>>(3*(rb*i+j)))&4;
     int q=signature(cross(X[i],Y[j]));
     if(q<0||(!q)!=un)return false;
   }
 }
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
 string row;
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
           if(op.p[ind]&&op.p[ind]!=v.v)continue;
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

// Stack of uncovered clauses. Every step loses at least one of
// at most 64 choices at each of at most ten variables.
vector<int> todo[641];
vector<pair<m,m>> cubes;
// Maximal subcubes of the projected outside colourings.
void make_cubes(){
 cubes.clear();
 for(int i=0;i<NZ;i++){
    m Y=Zeros[i];
    auto good=[&](m y,m allowed){
       if(lab[y]!=nn)return false;
       for(m b=allowed;b;b=(b-1)&allowed)if(lab[y^b]!=nn)return false;
       return true;
    };
    m possible=0;
    each(t,Y)if(lab[Y^bit(t)]==nn)possible|=bit(t);
    for(m a=possible;;a=(a-1)&possible){
       if(good(Y,a)){
          bool maximal=true;
          each(t,Boundary^a)if(good(Y^bit(t),a)){maximal=false;break;}
          if(maximal)cubes.emplace_back(Y,a);
       }
       if(!a)break;
    }
 }
 sort(cubes.begin(),cubes.end(),[](auto p,auto q){return popcount(p.second)>popcount(q.second);});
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
          if(p&m(x))continue;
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
    int which[12],where[12];
    struct Placed{m known=0;V at[12];};
    bool fix_label(Placed& Q,array<d,12>& D,m& up,int v,V y){
       if(!y)return true;
       if(Q.known&bit(v))return Q.at[v]==y;
       each(i,Q.known)if(Q.at[i]==y||(!dot(Q.at[i],y)!=bool(g[v]&bit(i))))return false;
       int p=signature(y);
       if(p<0||bool(p)!=bool(Boundary&bit(v)))return false;
       if(p){
          int i=which[v],j=where[v];
          d ok=fam[t[i]].code[j][p];
          if(D[i]&~ok){
             if(!(D[i]&=ok))return false;
             up|=bit(i);
          }
       }
       Q.at[v]=y;Q.known|=bit(v);
       each(j,g[v]&~Q.known){
          if(Q.known&bit(j))continue;
          m linked=g[j]&Q.known&~bit(v);
          if(linked){
             V r=cross(Q.at[countr_zero(linked)],y);
             if(r&&!fix_label(Q,D,up,j,r))return false;
          }else if(Boundary&bit(j)){
             int i=which[j];
             if(has_single_bit(D[i])){
                int q=fam[t[i]].opts[countr_zero(D[i])].s[where[j]];
                V r=q<20?cross(core[q-1],y):pos[q];
                if(r&&!fix_label(Q,D,up,j,r))return false;
             }
          }
       }
       return true;
    }
    bool fix_group(Placed& Q,array<d,12>& D,m& up,int i){
       auto& r=fam[t[i]];
       auto& o=r.opts[countr_zero(D[i])];
       for(int j=0;j<r.r;j++){
          int v=verts[i][j];
          V p=o.p[j];
          if(!p){
             if(Q.known&bit(v))continue;
             m near=g[v]&Q.known;
             if(!near)continue;
             p=cross(core[o.s[j]-1],Q.at[countr_zero(near)]);
          }
          if(!fix_label(Q,D,up,v,p))return false;
       }
       return true;
    }
    bool reduce(array<d,12>& D,m update,Placed& Q){
       while(update){
         int i=countr_zero(update);update^=bit(i);
         if(has_single_bit(D[i])&&!fix_group(Q,D,update,i))return false;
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
       State h{};
       each(i,U^Boundary)h.D[i]=1;
       cosine::Mask H[31]{};
       for(int i=0;i<k;++i)H[i]=edges[i];
       for(int i=0;i<n;++i)H[k+i]=g[i]<<k;
       for(int i=0;i<len;++i){
         auto& f=fam[t[i]];
         Option a=f.opts[countr_zero(D[i])];
         for(int j=0;j<f.r;++j){
            int v=verts[i][j];
            H[k+v]|=sup[a.s[j]];h.D[v]=unit(a.s[j]);
            each(z,sup[a.s[j]])H[z]|=bit(k+v);
         }
       }
       if(!h.prop())return false;
       ++leaves;
       bool ok=!cosine::Test().refuted(k+n,H,1);
       if(ok){cerr<<"labels";each(i,U)cerr<<" "<<countr_zero(h.D[i]);cerr<<endl;}
       return ok;
    }
    bool branch(array<d,12> D,m update,Placed Q,int depth=0){
       ++nodes;
       assert(depth<640);
       if(!reduce(D,update,Q))return false;
       int best=100;
       const array<d,12>* row=nullptr;
       auto& next=todo[depth+1];next.clear();
#if defined(__AVX512F__)
       auto v=_mm512_loadu_si512(D.data());
       unsigned mask=bit(len)-1;
#endif
       for(int id:todo[depth]){
         auto& R=rows[id];
         int cnt=0;
#if defined(__AVX512F__)
         auto w=_mm512_loadu_si512(R.data());
         if(_mm512_testn_epi64_mask(v,_mm512_andnot_si512(w,v))&mask)continue;
         cnt=popcount(_mm512_test_epi64_mask(v,w)&mask);
         for(int i=8;i<len;++i){
#else
         for(int i=0;i<len;++i){
#endif
            if(!(D[i]&~R[i])){cnt=100;break;}
            cnt+=bool(D[i]&R[i]);
         }
         if(!cnt)return false;
         if(cnt<100)next.push_back(id);
         if(cnt<best){best=cnt;row=&R;}
       }
       if(!row){
         int v=-1;
         for(int i=0;i<len;++i)if(!has_single_bit(D[i])&&(v<0||popcount(D[i])<popcount(D[v])))v=i;
         if(v<0)return verify(D);
         each(a,D[v]){
            D[v]=unit(a);if(branch(D,bit(v),Q,depth+1))return true;
         }
         return false;
       }
       update=0;
       for(int i=0;i<len;++i){
          d part=D[i]&(*row)[i];
          if(!part)continue;
          d rest=D[i]^part;D[i]=part;
          update|=bit(i);
          if(branch(D,update,Q,depth+1))return true;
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
               int a=verts[i][z],b=verts[j][w];
               int u=kind[a][b]+4*bool(g[a]&g[b]&~Boundary);
               tag|=u<<shift;shift+=3;
            }
            if(tag||(t[i]>=2&&t[j]>=2)){
               nbr[i]|=bit(j);ok[i][j]=table(t[i],t[j],tag);
            }
         }
       }
       if(!index_tri(x,force_rat,force_irr))return false;
       initial[best]&=fam[t[best]].canon;
       Placed Q{};
       for(int i=0;i<len;i++)for(int j=0;j<fam[t[i]].r;j++)which[verts[i][j]]=i,where[verts[i][j]]=j;
       if(!reduce(initial,bit(len)-1,Q))return false;
       for(auto [ys,toggle]:cubes){
          m bs[12]{},free_slots[12]{};
          for(int i=0;i<len;++i)
             for(int z=0;z<fam[t[i]].r;++z){
                if(ys&bit(verts[i][z]))bs[i]|=bit(z);
                if(toggle&bit(verts[i][z]))free_slots[i]|=bit(z);
             }
          for(int s=0;s<12;++s){
             array<d,12> r{};
             bool good=false,covered=false;
             for(int i=0;i<len;++i){
                auto& f=fam[t[i]];
                d b=f.bad[s][bs[i]];
                for(m q=bs[i]&free_slots[i];q;q=(q-1)&(bs[i]&free_slots[i]))
                   b&=f.bad[s][bs[i]^q];
                r[i]=b&initial[i];
                if(initial[i]==r[i]){covered=true;break;}
                if(r[i])good=true;
             }
             if(!covered){
               if(!good)return false;
               rows.push_back(r);
             }
          }
       }
       todo[0].resize(rows.size());iota(todo[0].begin(),todo[0].end(),0);
       return branch(initial,0,Q);
    }
};





I c[14][6];
string line;
struct Mixed{
 m u0;
 m rest,free_to_leave;
 m crossing[12],dd,CC,mandatory,any;
 m pairs[12];
 int k0;
 void leaf(){
    int j=k0;
    ++c[j][0];
    m fixed=dd,doubled=0,all=0;
    for(int z=0;z<j;++z){
       if(pairs[z]&dd)fixed|=pairs[z];
       doubled|=all&pairs[z];
       all|=pairs[z];
    }
    for(int z=0;z<tn;++z)if(!(triples[z]&u0))if(popcount(triples[z]&fixed)>1)return;
    ++c[j][1];
    if(popcount(any)<=1)for(m a:solutions[12]){
       m b=a&rest; if((CC|any)&~b) continue;
       int cost=popcount(b&free_to_leave)+popcount(b&(dd|any)&~CC)+popcount(b&doubled&~free_to_leave);
       if(cost>2)continue;
       bool hit=true;for(int t=0;t<j;++t)if(!(a&pairs[t])){hit=false;break;}
       if(hit)return;
    }
    ++c[j][2];


  Grouped H{};
  m seen=u0;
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
  each(i,U^seen)H.add(5,i);
  nodes=0;
  m force_rat=dd;
  for(;;){
     m old=force_rat;
     each(i,force_rat)force_rat|=g[i]&rest;
     if(old==force_rat)break;
  }
  if(H.run(int(u0),force_rat,0)){
    ++c[j][3];
    cerr<<"survivor "<<line<<" "<<u0<<" "<<j<<" "<<nodes<<"\n";
  }
  c[j][4]+=nodes;

 }
 void match(m left){
   if(!left){leaf();return;}
   int i=countr_zero(left);
   left^=bit(i);
   if(free_to_leave&bit(i)){
     any|=bit(i);
     match(left);
     any^=bit(i);
   }else if(!(g[i]&CC)){
     CC|=bit(i);dd|=bit(i);pairs[k0++]=bit(i);
     match(left);
     --k0;dd^=bit(i);CC^=bit(i);
   }
   m adj=crossing[i]&left;
   each(a,adj){
      pairs[k0++]=bit(i)|bit(a);
      if(!(mandatory&(bit(i)|bit(a))))match(left^bit(a));
      if(!(mandatory&bit(a))){
        dd|=bit(i);
        match(left^bit(a));
        each(b,adj&(bit(a)-1)&~mandatory){
           pairs[k0++]=bit(i)|bit(b);
           match(left^bit(a)^bit(b));
           --k0;
        }
        dd^=bit(i);
      }
      if(!(mandatory&bit(i))){
        dd|=bit(a);
        match(left^bit(a));
        each(b,crossing[a]&left&~mandatory){
           pairs[k0++]=bit(a)|bit(b);
           match(left^bit(a)^bit(b));
           --k0;
        }
        dd^=bit(a);
      }
      --k0;
   }
 }
 void run(m u){
   u0=u;k0=0;free_to_leave=U^notri;

   rest=U^u0;
   mandatory=0;
   each(i,rest){
    if(popcount(g[i])<2)mandatory|=bit(i);
    crossing[i]=paired[i]&rest;
   }
   Boundary=rest;
   if(!critical(rest))return;
   make_cubes();
   any=dd=CC=0;match(rest);
 }
};
int main(int argc,char** argv){
 assert(argc==2);
 int want=atoi(argv[1]);
 assert(2<=want&&want<=5);
 init();sym();setup();readpos();
 for(int i=0;i<k;++i)for(int j=0;j<k;++j){
   bool yes=false;
   for(m a:K)if(!(a&(bit(i)|bit(j))))yes=true;
   assert(yes);
 }
 int progress=0;
 while(cin>>line){
    if(++progress%2000==0)cerr<<"graphs "<<progress<<" tests "<<leaves<<endl;
    prepare(line);
    if(notri==U || n<7+want)continue;
    for(auto&v:solutions)v.clear();
    enum_ind(U,0);
    m active=U^notri;
    each(x,active)if(popcount(g[x])<3)active&=~bit(x);
    for(m u=active;u;u=(u-1)&active)if(popcount(U^u)>=7 && popcount(u)==want)Mixed{}.run(u);
 }
 cerr<<"graphs "<<progress<<" tests "<<leaves<<endl;
 for(int j=0;j<=11;++j)cout<<j<<" "<<c[j][0]<<" "<<c[j][1]<<" "<<c[j][2]<<" "<<c[j][3]<<" "<<c[j][4]<<"\n";
}
