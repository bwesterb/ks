// Inserted as members of Mini by chain_search.py.
#ifdef CHAIN_SURVEY
    long long bins[25]{};
    void observeChain(){
        using namespace Chain;
        assert(0<n&&n<=31);
        Row node;
        node.n=n;
        copy(G,G+n,node.G.begin());
        int reach=0;
        int k=seed(node,&reach);
        ++bins[0];
        bins[1]+=reach>=11;
        bins[2]+=reach>=22;
        bins[3]+=reach==n;
        if(k<=0)return;
        ++bins[4];
        bins[5]+=k>=2;
        bins[6]+=k>=3;
        int status=Formula::check(node);
        bool bad=status==1||status==2;
        bool neg=!signs(node.G,n,(1u<<n)-1);
        bins[7]+=neg;
        bins[8]+=bad;
        bins[9]+=neg && bad;
        bins[10]+=neg || bad;
        bins[11]+=status==4;
        bins[12]+=status==3;
        bins[13]+=status==1;
        if(!neg && !bad)refine(node,k,bins);
    }
    void printChain(){
        fprintf(stderr,"CHECK");
        for(auto v:bins)fprintf(stderr," %lld",v);
        fprintf(stderr,"\n");
    }
#else
   int whichChain=getenv("CHAIN")?atoi(getenv("CHAIN")):0;
   long long chartCount=0,chartConf=0,chartSigns=0,chartLen=0;
   uint32_t coreMask(){
       uint32_t m=(1u<<n)-1;
       for(;;){uint32_t prev=m; BITS(i,m)if(__builtin_popcount(m&G[i])<3)m^=1u<<i;if(prev==m)return m;}
   }
   // A previous graph containing every current core edge is a reason
   // to skip the test. This cache can only omit opportunities to prune.
   uint32_t previous[32]{};
   bool cutChain(){
      using namespace Chain;
      if(whichChain==0||n>31)return false;
      Row node;
      node.n=n;
      Mask used=coreMask();
      if(popcount(used)<10)return false;
      unsigned more=0;
      BITS(i,used){
          node.G[i]=G[i]&used;
          more|=node.G[i]&~previous[i];
      }
      if(!more)return false;
      for(int i=0;i<n;i++)previous[i]=G[i];
      auto prove=[&](int i,int j){
          if(base[i]&Chain::bit(j))return;
          int x=var[i][j];
          assert(x>0 && val[2*x]>0 && (G[i]&Chain::bit(j)));
          pc.push_back(2*x+1);
      };
      pc.clear();
      if(whichChain&1){
          int ex=seed(node,nullptr,used);
          if(ex<=0)return false;
          ++chartCount;
          int ok=Formula::check(node);
          if(ok==1||ok==2){
              assert(popcount(Formula::proof)>=6);
              // The path, the parent edges of the proof vertices,
              // and the failed equation suffice to give the conflict.
              ++chartConf;
              for(int i=1;i<4;i++)prove(node.path(i),node.path(i-1));
              BITS(i,Formula::proof) BITS(j,Formula::parents[i])prove(i,j);
              if(ok==2)prove(Formula::tail,Formula::last);
              goto success;
          }
      }
      if(whichChain&2){
          if(!used||signs(node.G,n,used))return false;
          ++chartSigns;
          BITS(i,used) BITS(j,G[i]&used&((1u<<i)-1))prove(i,j);
          goto success;
      }
      return false;
   success:
      chartLen+=pc.size();
      for(int l:pc)blk.push_back(-(l>>1));
      blk.push_back(0);
      return true;
   }
   void printChain(){
        fprintf(stderr,"CHECK %lld %lld %lld %lld\n",chartCount,chartConf,chartSigns,chartLen);
   }
#endif
