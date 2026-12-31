// 057zzad. No two forced ones on 25 rays and ten geometric bases.
// Reuses graph keys, strict projections and squared-cosine tests.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
constexpr Mask N=bit(15)-1;
constexpr int n=15;
constexpr int p=15,q=20,total=25;
constexpr Mask F=bit(p)|bit(q), Wp=Mask(15)<<16,Wq=Mask(15)<<21, W=Wp|Wq,All=bit(total)-1;
struct Statistics{
  uint64_t start=0,marks=0,able=0,test=0,duals=0,firsts=0,nodes=0,seconds=0,calls=0,angles=0,open=0;
  void print(){
      cerr<<"check start "<<start<<" marks "<<marks<<" able "<<able<<" test "<<test<<" duals "<<duals<<" first "<<firsts<<" nodes "<<nodes<<" both "<<seconds<<" calls "<<calls<<" angles "<<angles<<" open "<<open<<endl;
  }
} stats;
// Choose one or two extra neighbours in the residual graph.
struct Option {
    Mask picked,free;
    vector<Mask> thin,weak;
    bool ok(Mask other,int arrow)const {
        for(Mask a:arrow?weak:thin)if(!(other&a))return false;
        return true;
    }
};
// Vertices 0 to 14 are in the six residual bases.
// Centres p and q occupy 15 and 20, each followed by four mates.
struct Check{
    Graph base;
    Mask t[10]{};
    int mult[25]{};
    Mask priv=0,shared=0,often=0,needy=0;
    int touch[15]{};
    vector<Mask> reps;
    void assign(const Graph& g,Mask in,Mask out){
       for(int k=0;k<6;k++)if(!(t[k]&in)){
           for(Mask a=t[k]&~out;a;a&=a-1){
               int i=first(a);
               assign(g,in|bit(i),out|g[i]);
           }
           return;
       }
       reps.push_back(in);
    }
    int load(const Graph& h,int i){
        int k=0;
        for(Mask a=h[i]&~base[i];a;a&=a-1)k+=mult[first(a)];
        return k;
    }
    // Thin remaining contacts to a minimal list.
    bool finish(const Graph& h,const vector<Mask>& bad,Graph ban){
        stats.calls++;
        if(!Search::strict(h,total))return false;
        int used[25]{};
        Mask touch=(h[p]&~Wp)|(h[q]&~Wq);
        for(Mask a=touch;a;a&=a-1){
            int i=first(a),s=0;
            for(Mask b=h[i];b;b&=b-1){
                int j=first(b);
                s+=mult[j]-int((base[i]>>j)&1);
            }
            if(s>4)return false;
            used[i]=s;
        }
        for(Mask a=W;a;a&=a-1){
            int i=first(a);
            if(size_of(h[i])>6 || load(h,i)>5)return false;
        }
        if(bad.empty()){
            ++stats.angles;
            cosine::Test c;
            for(int d:{1,8,34})if(c.refuted(total,h.data(),d))return false;
            ++stats.open;
            for(int i=0;i<total;i++)cout<<h[i]<<" ";
            cout<<endl;
            return true;
        }
        Graph together{},edge{};
        for(Mask s:bad)for(Mask a=s;a;a&=a-1)together[first(a)]|=s;
        for(Mask a=W;a;a&=a-1){
            int i=first(a);
            if(size_of(h[i])==6 || used[i]==4)continue;
            int k=load(h,i);
            if(k>=5)continue;
            Mask d=neighbours(h,h[i]);
            Mask available=N | ((bit(i)&Wp)?Wq:0u);
            for(Mask b=available&together[i]&~(d|h[i]|neighbours(h,d)|ban[i]|often);b;b&=b-1){
                int j=first(b);
                if(mult[j]+k>5 || used[i]+mult[j]>4 || used[j]==4)continue;
                if((bit(j)&W) && (size_of(h[j])==6||load(h,j)==5))continue;
                link(edge,i,j);
            }
        }
        int low=99,pivot=-1; Mask row=0,partners=0;
        auto ask=[&](int i,Mask c){
            if(!c)return false;
            if(size_of(c)<low){low=size_of(c);pivot=i;partners=c;}
            return true;
        };
        for(Mask a=W;a;a&=a-1){
            int i=first(a);
            if(!(h[i]&N)&&!ask(i,edge[i]&N))return false;
        }
        for(Mask a=needy;a;a&=a-1){
            int i=first(a);
            for(Mask w:{Wp|bit(p),Wq|bit(q)})if(!(h[i]&w)&&!ask(i,edge[i]&w))return false;
        }
        for(Mask s:bad){
            int m=0;
            for(Mask a=s;a && m<low;a&=a-1)m+=size_of(a&edge[first(a)]);
            if(!m)return false;
            if(m<low){low=m;row=s;pivot=-1;}
        }
        for(Mask a=pivot<0?row:bit(pivot);a;a&=a-1){
            int i=first(a);
            for(Mask b=edge[i]&(pivot<0?a:partners);b;b&=b-1){
                int j=first(b);
                Graph hh=h;
                link(hh,i,j);
                vector<Mask> later;
                Mask m=bit(i)|bit(j);
                for(Mask s:bad)if((s&m)!=m)later.push_back(s);
                if(finish(hh,later,ban))return true;
                link(ban,i,j);
            }
        }
        return false;
    }
    // The remaining choices have omitted both p and q.
    void double_drop(const Graph& h){
        ++stats.seconds;
        vector<Mask> rows;
        for(Mask s:reps){
            for(int a:{16,17})if(!(h[a]&s))
            for(int b:{18,19})if(!(h[b]&s))
            for(int c:{21,22})if(!(h[c]&s))
            for(int d:{23,24})if(!(h[d]&s))rows.push_back(s|bit(a)|bit(b)|bit(c)|bit(d));
        }
        finish(h,rows,Graph{});
    }
    // Hold one centre at one and try omitting the other.
    void single(const Graph& h,const Option& X,const Option& Y,int i,Graph ban){
        ++stats.nodes;
        Mask outside=(i==p?Y.picked:X.picked),inside=(i==p?X.free:Y.free);
        Mask z=i==p?bit(q):bit(p);
        Graph edge{};
        for(int j=i+1;j<=i+4;j++){
            if(size_of(h[j])>=6)continue;
            int k=load(h,j);
            if(k>=5)continue;
            Mask d=neighbours(h,h[j]);
            edge[j]=inside&~(outside|h[j]|d|neighbours(h,d)|ban[j]);
            if(k==4)edge[j]&=priv;
        }
        int low=99;
        Mask row=0,slots=0;
        for(Mask s:reps)if(!(s&outside)){
            for(int j=i+1;j<i+3;j++)if(!(h[j]&(s|z))){
                for(int l=i+3;l<i+5;l++)if(!(h[l]&(s|z))){
                    int d=size_of(s&edge[j])+size_of(s&edge[l]);
                    if(!d)return;
                    if(d<low){low=d;row=s;slots=bit(j)|bit(l);}
                }
            }
        }
        if(!row){
#ifndef NO_SYMMETRY
            Mask a=h[i+1]&N,b=h[i+2]&N,c=h[i+3]&N,d=h[i+4]&N;
            if(c>d || (!(h[i+1]&z) && (a>b || pair(a,b)>pair(c,d))))return;
#endif
            if(i==p){
                stats.firsts++;
                if(!Search::strict(h,total))return;
                single(h,X,Y,q,Graph{});
            }else double_drop(h);
            return;
        }
        for(Mask a=slots;a;a&=a-1){
            int j=first(a);
            for(Mask b=edge[j]&row;b;b&=b-1){
                int k=first(b);
                Graph hh=h;
                link(hh,j,k);
                single(hh,X,Y,i,ban);
                ban[j]|=bit(k);
            }
        }
    }
    void test(const Graph& g,const Option& X,const Option& Y,int d){
       ++stats.marks;
       if(X.picked==Y.picked || (d&&(X.picked&Y.picked)))return;
       Mask common=X.picked&Y.picked;
       if(common && touch[first(common)])return;
       if(!X.ok(Y.picked,d)||!Y.ok(X.picked,0))return;
       ++stats.able;
       Mask ban=X.picked|Y.picked;
       Mask seen=0;
       for(Mask s:reps)if(!(s&ban))seen|=s;
       if(!seen || (shared&~seen))return;
       ++stats.test;
       Graph h=g;
       for(int j:{p,q})for(int w:{1,3}){
          link(h,j,j+w);link(h,j,j+w+1);link(h,j+w,j+w+1);
       }
       for(Mask a=X.picked;a;a&=a-1)link(h,p,first(a));
       for(Mask a=Y.picked;a;a&=a-1)link(h,q,first(a));
       if(d)link(h,q,16);
       for(Mask a=ban;a;a&=a-1)if(size_of(h[first(a)])>6)return;
       for(int i=0;i<total;i++)for(Mask a=h[i];a;a&=a-1){
          int j=first(a);
          if(!(base[i]&bit(j)) && (h[i]&h[j]))return;
          for(Mask b=a&(a-1);b;b&=b-1)if((h[j]&h[first(b)])!=bit(i))return;
       }
       if(!Search::strict(h,total))return;
       ++stats.duals;
       single(h,X,Y,p,Graph{});
    }
    Check(const Graph& g,const Graph& base0,Mask* z):base(base0){
       ++stats.start;
       for(int i=0;i<6;i++)t[i]=z[i];
       for(int j:{p,q})for(int w:{1,3}){
          link(base,j,j+w);link(base,j,j+w+1);link(base,j+w,j+w+1);
          t[6+2*(j==q)+w/2]=bit(j)|bit(j+w)|bit(j+w+1);
       }
       for(int i=0;i<total;i++){
          mult[i]=size_of(base[i])/2;
          if(i>=n)continue;
          if(mult[i]==1)priv|=bit(i);
          else shared|=bit(i);
          if(mult[i]>=3){
              often|=bit(i);

          }
       }
       for(int i=0;i<6;i++) {
           Mask outside=0;
           for(int j=0;j<6;j++)if(!(t[i]&t[j]))outside|=t[j];
           for(Mask a=t[i];a;a&=a-1)if(!(g[first(a)]&outside))needy|=bit(first(a));
       }
       if(needy&often)return;
       for(Mask a=priv;a;a&=a-1){
           int i=first(a);
           for(Mask b=g[i];b;b&=b-1){
               int j=first(b);
               touch[i]+=mult[j]-int((base[i]>>j)&1);
           }
       }

       assign(g,0,0);
       vector<Option> rows[2];
       for(Mask a=priv;a;a&=a-1){
           int i=first(a);
           if(size_of(g[i])>=6 || touch[i]>2)continue;
           Mask pick=bit(i);
           for(Mask b=((a&(a-1))&~(g[i]|neighbours(g,g[i])))|bit(15);b;b&=b-1){
               int j=first(b),small=(j==15);
               if(!small && (size_of(g[j])>=6||touch[j]>2))continue;
               Option x;
               x.picked=pick|(small?0:bit(j));
               x.free=N&~(x.picked|neighbours(g,x.picked)|often);
               if(size_of(x.free)<4 || (needy&~(x.free|x.picked)))continue;
               for(Mask s:reps){
                   int k=size_of(s&x.free);
                   if(k<2)x.thin.push_back(s);
                   if(k==0)x.weak.push_back(s);
               }
               rows[small].push_back(std::move(x));
           }
       }
       for(unsigned i=0;i<rows[0].size();i++){
          for(unsigned j=0;j<i;j++)test(g,rows[0][i],rows[0][j],0);
          for(auto& y:rows[1])test(g,rows[0][i],y,1);
       }
    }
};

// Generate the six residual bases with three excess occurrences.
struct Rgraphs{
  Graph g0{};
  int s;
  Mask t[6]{};
  set<Graph> seen;
  uint64_t pass=0,cnt[20]{},sum=0;
  void tri(int i,int a,int b,int c){
    link(g0,a,b);link(g0,b,c);link(g0,c,a);
    t[i]=bit(a)|bit(b)|bit(c);
  }
  void bow(int i,int a){
    tri(i,a,a+1,a+2);tri(i+1,a,a+3,a+4);
  }
  void grow(const Graph& g,int d){
    if(!seen.insert(key(g,n)).second)return;
    ++cnt[d];
    if(!Search::strict(g,n))return;
    ++pass;
    Check c(g,g0,t);
    for(int i=0;i<n;i++){
      Mask far=bit(i);
      for(int w=0;w<3;w++)far|=neighbours(g,far);
      for(Mask a=(bit(i)-1)&~far;a;a&=a-1){
         Graph h=g;
         link(h,i,first(a));
         grow(h,d+1);
      }
    }
  }
  Rgraphs(int s):s(s){
    if(s==0){ bow(0,0);tri(2,0,5,6);tri(3,0,7,8);tri(4,9,10,11);tri(5,12,13,14); }
    if(s==1){ bow(0,0);tri(2,0,5,6);bow(3,7);tri(5,12,13,14); }
    if(s==2){ bow(0,0);tri(2,0,5,6);tri(3,1,7,8);tri(4,9,10,11);tri(5,12,13,14); }
    if(s==3){ bow(0,0);bow(2,5);bow(4,10); }
    if(s==4){ bow(0,0);tri(2,1,5,6);bow(3,7);tri(5,12,13,14); }
    if(s==5){ bow(0,0);tri(2,1,5,6);tri(3,3,7,8);tri(4,9,10,11);tri(5,12,13,14); }
    if(s==6){ bow(0,0);tri(2,1,5,6);tri(3,2,7,8);tri(4,9,10,11);tri(5,12,13,14); }
    grow(g0,0);
    cerr<<"seconds "<<double(clock())/CLOCKS_PER_SEC<<" case "<<s<<" seen "<<seen.size()<<" pass "<<pass<<" counts ";
    for(int i=0;i<13;i++)cerr<<cnt[i]<<" ";
    cerr<<endl;stats.print();
  }
};
}
int main(int argc,char**argv){
   assert(argc==1 || argc==3);
   for(int s=argc>1?stoi(argv[1]):0;s<=(argc>2?stoi(argv[2]):6);s++)Rgraphs z(s);
   assert(stats.open==0);
}
