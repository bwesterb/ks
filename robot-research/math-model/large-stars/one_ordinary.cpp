// 057zzaf. Ten geometric bases on 25 real rays cannot force one.
// Reuse both projection tests of 051k and squared-cosine intervals.
#include <ctime>
#include <functional>
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
constexpr Mask N=bit(20)-1;
constexpr int n=20;
#include "real_path_signs.hpp"

struct Totals{
  uint64_t solves=0,groups=0,rows=0,links=0,sides=0,quad=0,repair=0,arrows=0,sign=0,phase=0,open=0;
  void log(){
     cerr<<"R "<<solves<<" groups "<<groups<<" rows "<<rows<<" links "<<links<<" sides "<<sides<<" quad "<<quad<<" repair "<<repair<<" arrows "<<arrows<<" sign "<<sign<<" intervals "<<phase<<" open "<<open<<" ";
  }
} tests;
using U=uint64_t;
struct Kernel{
    const Graph &g;
    const Mask *basis;
    const int *r;

    Mask never[n]{};
    struct Choice{
      Mask mask,close;
      U empty;
      Mask missed[5]{};
      int count=0;
      bool check(Mask a,Mask b)const{
          int n=int(size_of(a)==1||size_of(b)==1);
          for(int i=0;i<count;i++)if(missed[i]&~(a|b))if(++n>1)return false;
          return true;
      }
      vector<int> partner;
    };
    vector<Choice> choices;
    vector<Mask> rows;
    U hit[n]{};
    void pick(Mask yes,Mask no){
        for(int i=0;i<8;i++)if(!(basis[i]&yes)){
            for(Mask a=basis[i]&~no;a;a&=a-1){
                int j=first(a);
                pick(yes|bit(j),no|g[j]);
            }
            return;
        }
        rows.push_back(yes);
    }
    Mask low[8]{},arrow[n]{},anti[n]{};
    Mask privateLow=0;
    // A choice lists all neighbours in the residual graph of one mate.
    // Its opposite mate has a disjoint choice with independent union.
    void subsets(Mask s,Mask av,int left,int load,Mask near,U blocked){
       for(Mask a=av;a;a&=a-1){
           int i=first(a);
           if(load<r[i])continue;
           Choice t{s|bit(i),near|g[i]|bit(i),~(blocked|hit[i])};
           int faults=0;
           for(int j=0;j<8;j++)if(t.mask&basis[j]){
              Mask m=low[j]&~t.mask;
              if(m)t.missed[t.count++]=m;
              if(size_of(m)>1)faults++;
           }
           if(faults>1)continue;
           choices.push_back(std::move(t));
           if(left>1)subsets(s|bit(i),a&~never[i],left-1,load-r[i],near|g[i]|bit(i),blocked|hit[i]);
       }
    }
    // The first two mates are opposite, as are the last two.
    void test(int i,int j,int k,int l){
       tests.quad++;
       auto &a=choices[i],&b=choices[j],&c=choices[k],&d=choices[l];
       if(!a.check(c.mask,d.mask)||!b.check(c.mask,d.mask)||!c.check(a.mask,b.mask)||!d.check(a.mask,b.mask))return;
       tests.repair++;
       Mask H=a.mask|b.mask|c.mask|d.mask;
       Mask seen=0;
       for(Mask t=privateLow&~H;t;t&=t-1){
           int x=first(t);
           if((H|seen)&arrow[x])return;
           if(anti[x]&~H)return;
           seen|=arrow[x];
       }
       tests.arrows++;
       Graph h=g;
       link(h,20,21);link(h,22,23);
       int u=20;
       for(int a:{i,j,k,l}){
          link(h,u,24);
          for(Mask b=choices[a].mask;b;b&=b-1)link(h,u,first(b));
          ++u;
       }
       if(!Search::strict(h,25))return;

       Linear sys;if(!sys.reduce(h,25))return;
       ++tests.sign;
       if(!PhaseOrder(h,20,2).possible())return;
       ++tests.phase;
       cosine::Test cf;
       for(int d:{1,8,34})if(cf.refuted(25,h.data(),d))return;
       ++tests.open;
       for(auto a:h)cout<<a<<" ";cout<<endl;
    }
    Kernel(const Graph& g,Mask *t,const int *m,const Graph& base):g(g),basis(t),r(m){
       tests.solves++;
       pick(0,0);
       if(rows.empty())return;
       tests.rows+=rows.size();
       Mask av=0;
       for(int i=0;i<n;++i){
          never[i]=g[i]|neighbours(g,g[i]);
          if(r[i]<=2)av|=bit(i);
       }
       for(int i=0;i<n;++i)if(r[i]==1&&size_of(g[i])==3){
           privateLow|=bit(i);
           arrow[i]=g[i]&~base[i];
       }
       for(int i=0;i<n;++i)if(arrow[i]&&r[first(arrow[i])]==1){
          anti[i]=base[first(arrow[i])]&privateLow;
       }
       for(int i=0;i<8;i++){
          Mask ext=0;
          for(int j=0;j<8;j++)if(!(basis[j]&basis[i]))ext|=basis[j];
          for(Mask a=basis[i];a;a&=a-1)if(size_of(g[first(a)]&ext)<2)low[i]|=a&-a;
       }
       // A sample of colourings rejects many non-partners immediately.
       int L=rows.size();
       for(int i=0;i<64;i++){
          Mask s=rows[(i*L)>>6];
          for(Mask a=s;a;a&=a-1)hit[first(a)]|=U(1)<<i;
       }
       choices.reserve(180);
       subsets(0,av,4,5,0,0);
       tests.groups+=choices.size();
       // Cross-wing partners jointly hit every residual colouring.
       int k=choices.size();
       for(int i=0;i<k;i++){
           auto &a=choices[i];
           for(int j=i+1;j<k;j++){
               auto &b=choices[j];
               if((a.empty&b.empty)||(a.mask&b.mask))continue;
               bool ok=true;
               Mask both=a.mask|b.mask;
               for(Mask s:rows)if(!(s&both)){ok=false;break;}
               if(ok){a.partner.push_back(j);b.partner.push_back(i);tests.links++;}
           }
       }
       // Find a four-cycle of partners with i least and j<l.
       for(int i=0;i<k;i++){
           auto &a=choices[i];
           for(int j:a.partner)if(j>i){
              auto &b=choices[j];
              for(int l:a.partner)if(l>j && !(b.close&choices[l].mask)){
                 tests.sides++;
                 for(int r:b.partner)if(r>i && !(a.close&choices[r].mask) && binary_search(choices[l].partner.begin(),choices[l].partner.end(),r))test(i,r,j,l);
              }
           }
       }
    }
};

struct Count{
 uint64_t can=0,fixed=0,probes=0,nodes=0,all=0,dense=0,beyond=0;
 uint64_t bins[25]{};
 void show(){
   cerr<<"fixed "<<fixed<<" can "<<can<<" probes "<<probes<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<" nodes "<<nodes<<" all "<<all<<" dense "<<dense<<" add "<<beyond<<" counts ";
   for(int i=13;i<=24;i++)cerr<<bins[i]<<" ";cerr<<endl;
 }
};
using Layout=array<Mask,8>;
// Repeated labels have incidence masks on the eight rows.
// Add a label only when the rows carrying it belong to distinct components.
struct Forest {
   int k,r[4]{};
   set<Layout,greater<Layout>> rows;
   void grow(int s,Layout comp,Layout labels){
      if(s==k){
         Layout best=labels;
         array<int,4> p{0,1,2,3};
         do{
            Layout v{};
            bool ok=true;
            for(int i=0;i<k&&ok;i++){
               if(r[i]!=r[p[i]])ok=false;
               for(int j=0;j<8;j++)if(labels[j]&bit(i))v[j]|=bit(p[i]);
            }
            if(!ok)continue;
            sort(v.begin(),v.end(),greater<Mask>());
            best=max(best,v);
         }while(next_permutation(p.begin(),p.begin()+k));
         rows.insert(best);
         return;
      }
      for(Mask a=1;a<256;++a)if(size_of(a)==r[s]){
          Mask c=0;
          Layout cl=comp,ll=labels;
          bool ok=true;
          for(Mask b=a;b;b&=b-1){
             int i=first(b);
             if((c&comp[i])||size_of(labels[i])==3){ok=false;break;}
             ll[i]|=bit(s);
             c|=comp[i];
          }
          if(!ok)continue;
          for(Mask b=c;b;b&=b-1)cl[first(b)]=c;
          grow(s+1,cl,ll);
      }
   }
   Forest(int k):k(k){
       for(int i=0;i<k;i++)r[i]=2+(i<4-k);
       Layout comp{};
       for(int i=0;i<8;i++)comp[i]=bit(i);
       grow(0,comp,Layout{});
   }
};
struct Input{
   Count stat{};
   Graph base{};
   int r[n]{};
   vector<pair<int,int>> twins;
   Mask basis[8]{},shared=0,need=0;
   Mask occ[n]{};
   struct Map{
       Mask arr[4][256]{};
       Mask operator()(Mask t)const{
           return arr[0][t&255]|arr[1][(t>>8)&255]|arr[2][(t>>16)&255]|arr[3][t>>24];
       }
   };
   vector<Map> maps;
   Mask block[n][n]{};
   int cols[8][8]{};
   Mask known=0;
   void setup(int k){
       int val=27;
       for(int i=0;i<8;i++){
           for(Mask a=basis[i];a;a&=a-1)occ[first(a)]|=bit(i);
           for(int j=i+1;j<8;j++){
               cols[i][j]=cols[j][i]=val;
               Mask b=bit(val--);
               if(basis[i]&basis[j])continue;
               for(Mask a=basis[i];a;a&=a-1)for(Mask s=basis[j];s;s&=s-1){
                   int u=first(a),v=first(s);
                   if((base[u]&bit(v)))known|=b;
                   block[u][v]|=b;
                   block[v][u]|=b;
               }
           }
       }
       array<int,8> p{};
       iota(p.begin(),p.end(),0);
       while(next_permutation(p.begin(),p.end())){
          bool ok=true;
          for(int i=0;i<k&&ok;i++){
              Mask z=0;
              for(Mask a=occ[i];a;a&=a-1)z|=bit(p[first(a)]);
              ok=find(occ,occ+k,z)!=occ+k;
          }
          if(!ok)continue;
          maps.emplace_back();
          Map &m=maps.back();
          for(int i=0;i<8;i++)for(int j=0;j<i;j++){
             int b=cols[i][j];
             for(int z=1;z<256;z++)if(z&bit(b&7))m.arr[b>>3][z]|=bit(cols[p[i]][p[j]]);
          }
       }
   }
   // Cells marks disjoint pairs of rows carrying a contact.
   void visit(const Graph& g,Mask open,Graph ban,int e,Mask cells){
      ++stat.nodes;
      Graph edge{};
      Mask poss=0;
      for(int i=0;i<n;i++){
         Mask d=neighbours(g,g[i]);
         edge[i]=N&~(d|g[i]|neighbours(g,d)|ban[i]);
         if(edge[i])poss|=bit(i);
      }
      if(open&~poss)return;
      for(auto[i,j]:twins){
          Mask d=(g[i]^g[j])|edge[i]|edge[j];
          d&=~(bit(i)|bit(j));
          Mask b=d&-d;
          if((g[j]&b)&&!(b&(g[i]|edge[i])))return;
      }
      bool exact=true;
      for(auto[i,j]:twins){
          Mask d=(g[i]^g[j])&~(bit(i)|bit(j));
          if((g[j]&(d&-d))){exact=false;break;}
      }
      if(e>=8&&!Search::strict(g,n))return;
      int low=99;
      Mask pivot=0;
      if(open){
         for(Mask a=open;a;a&=a-1){
             int i=first(a);
             int k=size_of(edge[i]);
             if(k<low){low=k;pivot=bit(i);}
         }
      } else {
         ++stat.all;
         if(e>=13&&exact){
             assert(e<=24 && size_of(cells)==e);
             ++stat.dense;stat.bins[e]++;
             Mask possible=0;
             bool can=true;
             for(const Map& m:maps){
                 stat.probes++;
                 if(m(cells)<cells){
                     can=false;
                     if(!possible){
                       possible=cells;
                       for(Mask a=poss;a;a&=a-1){
                         int i=first(a);
                         for(Mask b=edge[i]&a;b;b&=b-1)possible|=block[i][first(b)];
                       }
                     }
                     if(m(possible)<cells)return;
                     break;
                 }
             }
             if(can){
                 ++stat.can;
                 Linear x;
                 if(x.reduce(g,20)){
                    stat.fixed++;
                    Kernel z(g,basis,r,base);
                 }
             }
         }
         pivot=poss;
      }
      for(Mask a=pivot;a;a&=a-1){
         int i=first(a);
         for(Mask b=edge[i]&(open?N:a);b;b&=b-1){
            int j=first(b);
            Graph h=g;
            link(h,i,j);
            if(!open)stat.beyond++;
            visit(h,open&~(bit(i)|bit(j)),ban,e+r[i]*r[j],cells|block[i][j]);
            link(ban,i,j);
         }
      }
      return;
   }
   Input(int k,int idx,Layout labels){
      int m=k;
      for(int j=0;j<8;j++){
          basis[j]=labels[j];
          while(size_of(basis[j])<3)basis[j]|=bit(m++);
          for(Mask a=basis[j];a;a&=a-1){
              int i=first(a);base[i]|=basis[j]&~bit(i);
          }
      }
      assert(m==n);
      int e=0;
      for(int i=0;i<n;i++){
         r[i]=size_of(base[i])/2;
         if(r[i]>1)shared|=bit(i);
         for(int j=0;j<i;j++)if(!((base[i]^base[j])&~(bit(i)|bit(j))))twins.emplace_back(i,j);
      }
      for(int i=0;i<8;i++){
          Mask ext=0;
          for(int j=0;j<8;j++)if(!(basis[i]&basis[j])){
              ext|=basis[j];
              e+=int(j<i && (basis[j]&neighbours(base,basis[i])));
          }
          for(Mask a=basis[i];a;a&=a-1)if(!(base[first(a)]&ext))need|=bit(first(a));
      }
      setup(k);assert(size_of(known)==e);cerr<<"aut "<<maps.size()+1<<" shape "<<idx<<" low "<<size_of(need)<<" e "<<e<<" "<<flush;
      visit(base,need,Graph{},e,known);
      assert(!tests.open);
      tests.log();tests=Totals{};stat.show();
   }
};
}
int main(int argc,char**argv){
   assert(argc==1||argc==3);
   int i=0,start=argc>1?stoi(argv[1]):1,last=argc>2?stoi(argv[2]):15;
   for(int k:{4,3,2}){
       Forest f(k);
       for(auto a:f.rows){
          i++;
          if(i>=start&&i<=last)Input test(k,i,a);
       }
   }
   assert(i==15);
}
