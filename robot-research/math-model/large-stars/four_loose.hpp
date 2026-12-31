// 057zzae. Four loose bases leave only thirteen other rays.
// Here we retain all actual extra edges.
namespace loose {
using U=uint64_t;
U bit64(int j){return U(1)<<j;}
int first64(U u){assert(u);return __builtin_ctzll(u);}
struct LooseCount{
  uint64_t runs=0,nodes=0,cons=0,leaves=0,sign=0,open=0;
  void log(){cerr<<"runs "<<runs<<" nodes "<<nodes<<" cons "<<cons<<" leaves "<<leaves<<" sign "<<sign<<" open "<<open<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;}
} st;
using D=array<U,12>;
struct Joint{
   Graph g{};
   int m,b;
   Mask r[64],near[64],old[20];
   U order[4][64]{},hit[20]{},uses[13]{};
   vector<Mask> bases;
   Mask privateR=0,F,oldF,oldZ,cubic,needs2,invalid=0;
   vector<Mask> good;
   static constexpr Mask M=4095,firsts=M/7;
   Mask C[12],forced[2][4096],need[4096]{};
   U adj[12][12][64]{};
   int ind;
   // Enumerate possible sets of old neighbours of one loose slot.
   // Their indices, up to 63 values, are the bits in a domain.
   void sets(Mask z,Mask a){
       int i=m++;assert(i<64);r[i]=z;near[i]=neighbours(g,z);
       for(Mask q=z;q;q&=q-1)uses[first(q)]|=bit64(i);
       for(;a;a&=a-1){
           int k=first(a);
           sets(z|bit(k),a&~(g[k]|neighbours(g,g[k])));
       }
   }
   void colour(Mask s,Mask av){
      for(Mask t:bases)if(!(s&t)){
          for(Mask a=t&av;a;a&=a-1)colour(s|(a&-a),av&~g[first(a)]);
          return;
      }
      assert(b<20);old[b]=s;
      for(Mask a=s;a;a&=a-1)hit[b]|=uses[first(a)];
      ++b;
   }
   Joint(const Graph& h,Mask f):g(h),m(0),b(0){
      // Exactly two labelled old systems on the inputs from the generator.
      constexpr Mask first_case[13]={270,533,1091,417,2594,2200,5252,4200,9,18,68,48,192};
      constexpr Mask second_case[13]={910,1169,2337,4673,1122,2132,4152,3,5,9,18,36,72};
      assert(equal(g.begin(),g.begin()+13,first_case)||equal(g.begin(),g.begin()+13,second_case));
      for(int i=13;i<25;i++)assert(g[i]==((7u<<(13+3*((i-13)/3)))^bit(i)));
      F=f>>13;oldF=f&8191;oldZ=neighbours(g,oldF);
      assert((F&firsts)==F);
      Mask shared=0;
      for(int i=0;i<13;i++)if(size_of(g[i])>2)shared|=bit(i);
      for(int i=0;i<13;i++)if((shared&bit(i))&&(size_of(g[i])>4||size_of(g[i]&shared)<3))invalid|=bit(i);
      for(int i=0;i<13;i++){
         if(size_of(g[i])==2)privateR|=bit(i);
         for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
            int j=first(a);
            Mask s=g[i]&g[j]&(bit(j)-1);
            if(s)bases.push_back(s|bit(i)|bit(j));
         }
      }
      sets(0,8191);
      colour(0,8191);
      assert(m<64);
      cerr<<"sites "<<m<<" rows "<<b<<endl;
      for(int i=0;i<m;i++)for(int j=0;j<m;j++){
         if(size_of(r[i]&r[j])<=1)order[0][i]|=bit64(j);
         if(!(r[i]&r[j]))order[1][i]|=bit64(j);
         if(!((r[i]|near[i])&r[j]))order[2][i]|=bit64(j);
      }
   }
   void site(int k,Mask s,vector<Mask>& bad){
       if(k==4){bad.push_back(s);if((s&F)==F)good.push_back(s);return;}
       for(int i=3*k;i<3*k+3;i++)if(!(C[i]&s))site(k+1,s|bit(i),bad);
   }
   void setup(const Graph& h,int idx){
      ++st.runs;ind=idx;
      good.clear();
      Mask zero=neighbours(h,F);
      cubic=M&~(F|neighbours(h,zero));
      needs2=7*F&~F;
      for(int i=0;i<12;i++){
          C[i]=h[i];

      }
      vector<Mask> bad;site(0,0,bad);
      if(good.empty())return;
      for(Mask s:good){
         need[s]=0;
         for(Mask q=F;q;q&=q-1){
            int i=first(q);
            Mask E=neighbours(h,s&~bit(i));
            need[s]|=(6<<i)&~E;
         }
      }
      // Index by whether the old colouring contains oldF, then by the
      // mask of loose slots that could be blocked by its selections.
      for(int j=0;j<2;j++)for(int i=0;i<4096;i++){
          Mask t=0;
          for(Mask v:bad){
             if(j&&(v&F)==F)continue;
             Mask u=v&i;
             if(!u){t=4096;break;}
             if(!(u&(u-1)))t|=u;
          }
          forced[j][i]=t;
      }
      D d{};
      for(int i=0;i<12;i++){
         for(int j=0;j<12;j++)if(j!=i){
             int type=(h[i]&bit(j))?2:(h[i]&h[j])?1:0;
             bool same=(!((bit(i)|bit(j))&F)&&i/3==j/3&&!((h[i]^h[j])&~(bit(i)|bit(j))));
             for(int z=0;z<m;z++){
                U c=order[type][z];
                if(same)c&=i<j?~(bit64(z)-1):(bit64(z+1)-1);
                adj[i][j][z]=c;
             }
         }
         int e=size_of(C[i])-2;
         for(int z=0;z<m;z++){
            int t=size_of(r[z]);
            if(!t&&!e)continue;
            if((needs2&bit(i))&&t+e<2)continue;
            if(((zero&bit(i))||(r[z]&oldF))&&t+e>4)continue;
            if((F&bit(i))&&(r[z]&(oldF|invalid)))continue;
            if(t+e==1){
                if(t&&(r[z]&(oldF|neighbours(g,oldZ))))continue;
                if(e&&(h[i]&~(7u<<(3*(i/3)))&~cubic))continue;
            }
            d[i]|=bit64(z);
         }
         if(!d[i])return;
      }
      visit(d,0);
   }
   void leaf(const D& d){
      st.leaves++;
      Graph h=g;
      for(int i=0;i<12;i++){
          h[i+13]=C[i]<<13;
          for(Mask a=r[first64(d[i])];a;a&=a-1)link(h,i+13,first(a));
      }
      Mask mate=neighbours(h,oldF|(F<<13));
      for(Mask a=mate;a;a&=a-1){
          int i=first(a);
          if(size_of(h[i])>6)return;
          if(i<13&&size_of(g[i])==4){
            int w=0;
            for(Mask p=h[i];p;p&=p-1){
              int j=first(p),q=size_of(g[j])/2-int(bool(g[i]&bit(j)));
              if(q>2)return;
              w+=q;
            }
            if(w>6)return;
          }
      }
      if(!Search::strict(h,25))return;
      Linear sys;if(!sys.reduce(h,25))return;
      ++st.sign;
      cosine::Test cf;
      for(int j:{1,8,34})if(cf.refuted(25,h.data(),j))return;
      st.open++;
      cout<<ind;for(auto a:h)cout<<" "<<a;cout<<endl;
   }
   void visit(D d,Mask done){
      ++st.nodes;

      if(st.nodes%100000000==0)st.log();
      for(;;){
        st.cons++;
        Mask now=0;
        for(int i=0;i<12;i++)if(!(d[i]&(d[i]-1)))now|=bit(i);
        for(Mask a=now&~done;a;a&=a-1){
           int i=first(a),z=first64(d[i]);
           for(int j=0;j<12;j++)if(i!=j){
               if(!(d[j]&=adj[i][j][z]))return;
           }
        }
        bool again=false;
        for(int i=0;i<12;i++)if(!(now&bit(i))&&!(d[i]&(d[i]-1)))again=true;
        done=now;
        if(again)continue;
        // A bad selection needs a blocked slot. A good selection
        // needs each replacement at a loose forced member blocked.
        int sols=0,only=0;Mask chosen=0;
        for(int k=0;k<b;k++){
            Mask may=0,must=0;
            for(int i=0;i<12;i++){
                if(hit[k]&d[i])may|=bit(i);
                if(!(~hit[k]&d[i]))must|=bit(i);
            }
            bool ok=(old[k]&oldF)==oldF;
            Mask q=forced[ok][may];
            if(q==4096)return;
            for(Mask a=q&~must;a;a&=a-1){d[first(a)]&=hit[k];again=true;}
            if(ok)for(Mask s:good)if((need[s]&~may)==0 && !(must&s)){
                ++sols;only=k;chosen=s;if(sols>1)break;
            }
        }
        if(!sols)return;
        if(sols==1){
           for(Mask a=chosen|need[chosen];a;a&=a-1){
              int i=first(a);
              U q=d[i]&((bit(i)&chosen)?~hit[only]:hit[only]);
              if(!q)return;
              if(q!=d[i]){d[i]=q;again=true;}
           }
        }
        // Each old private member needs contacts in one or two
        // different loose bases, depending on its possible targets.
        for(Mask a=privateR;a;a&=a-1){
            U q=uses[first(a)];
            Mask may=0,must=0;
            for(int i=0;i<12;i++){
                if(d[i]&q)may|=bit(i);
                if(!(d[i]&~q))must|=bit(i);
            }
            Mask sites=(may|(may>>1)|(may>>2))&firsts;
            if(!sites)return;
            int lo=(may&cubic)?1:2;
            if(size_of(sites)<lo)return;
            if(size_of(sites)==lo)for(Mask s=sites;s;s&=s-1){
                Mask v=may&(7<<first(s));
                if(lo==1)v&=cubic;
                if(!v)return;
                if(!(v&(v-1)) && !(v&must)){
                   d[first(v)]&=q;again=true;
                }
            }
        }
        if(!again)break;
      }
      if(done==M){leaf(d);return;}
      int best=99,pivot=-1;
      for(Mask a=M&~done;a;a&=a-1){
         int i=first(a),k=__builtin_popcountll(d[i]);
         if(k<best){best=k;pivot=i;}
      }
      for(U a=d[pivot];a;a&=a-1){
          D e=d;e[pivot]=a&-a;
          visit(e,done);
      }
   }
   set<Graph> seen;
   void generate(const Graph& h){
       Graph q=h;
       for(Mask a=F;a;a&=a-1)q[first(a)]|=a&-a;
       if(!seen.insert(key(q,12)).second)return;
       setup(h,seen.size());
       for(int i=0;i<12;i++){
           Mask far=bit(i);
           for(int k=0;k<3;k++)far|=neighbours(h,far);
           if(bit(i)&F)far|=F;
           for(Mask a=(bit(i)-1)&~far;a;a&=a-1){
              Graph e=h;link(e,i,first(a));generate(e);
           }
       }
   }
   void run(){
      for(int i=0;i<b;i++)if((old[i]&oldF)==oldF){
          Graph h{};
          for(int i=0;i<12;i++)h[i]=g[i+13]>>13;
          generate(h);break;
      }
   }
};
}
