// 057zzac. Ten geometric bases, three prescribed forced centres.
// Reuses graph keys, strict projections and squared-cosine tests.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace{
constexpr int n=25;
constexpr Mask N=bit(n)-1,F=7,H=bit(15)-1,R=N^H;
constexpr Mask wing(int p){return Mask(15)<<(3+4*p);}
struct Count{
 uint64_t bare=0,skeleton=0,marks=0,one=0,two=0,start=0,nodes=0,finish=0,angles=0,open=0;
 void print(){
 cerr<<"seconds "<<double(clock())/CLOCKS_PER_SEC<<" bare "<<bare<<" skeleton "<<skeleton<<" marks "<<marks<<" one "<<one<<" two "<<two<<" start "<<start<<" nodes "<<nodes<<" finish "<<finish<<" angles "<<angles<<" open "<<open<<endl;
 }
} stats;
// F consists of vertices 0,1,2. Their wing mates are 3 to 14.
// H is F and all these mates. R consists of vertices 15 to 24.
struct Support{
   Graph g{};
   int shape;
   Mask t[10]{};
   vector<Mask> reject[3];
   bool done=false;
   array<int,3> order={0,1,2};
   // Try omitting just centre i while retaining the other two.
   void colours(int i, Mask sel,Mask ban) {
       for(Mask u:t)if(!(u&sel)){
           for(Mask a=u&~ban;a;a&=a-1){
               int j=first(a);
               colours(i,sel|bit(j),ban|g[j]);
           }
           return;
       }
       reject[i].push_back(sel);
   }
   Mask b0[25]{};int mult[25]{};
   // Finish by blocking all rows containing at most one centre.
   bool complete(const Graph& h,const vector<Mask>& bad,Graph ban){
       stats.finish++;
       if(!Search::strict(h,n))return false;
       Graph cand{},raw{},joint{};
       Mask Z=neighbours(h,F);
       for(int i=3;i<n;i++){
           if((bit(i)&Z)&&size_of(h[i])>6)return false;
           if(bit(i)&H){
               int k=0;
               for(Mask a=h[i]&~b0[i];a;a&=a-1){
                   int j=first(a);
                   if(mult[j]>2)return false;
                   k+=mult[j];
               }
               if(k>5)return false;
           }
       }
       if(bad.empty()){
           stats.angles++;
           cosine::Test test;
           for(int d:{1,8,34})if(test.refuted(n,h.data(),d))return false;
           stats.open++;
           return true;
       }
       for(Mask s:bad)for(Mask a=s;a;a&=a-1)joint[first(a)]|=s;
       for(int i=3;i<n;i++){
           if((bit(i)&Z)&&size_of(h[i])>=6)continue;
           if(mult[i]>=3)continue;
           Mask q=neighbours(h,h[i]);
           raw[i]=N&joint[i]&~(bit(i)|h[i]|q|neighbours(h,q)|ban[i]|F);
           if(bit(i)&R)raw[i]&=H;
       }
       int low=999,pivot=-1; Mask row=0,partners=0;
       for(int i=3;i<n;i++){
           for(Mask a=raw[i];a;a&=a-1)if(raw[first(a)]&bit(i))cand[i]|=bit(first(a));
           if(mult[i]==1){
               Mask extra=h[i]&~b0[i];
               if(!extra || (size_of(extra)==1 && (extra&F))){
                   if(!cand[i])return false;
                   if(size_of(cand[i])<low){
                       low=size_of(cand[i]);pivot=i;partners=cand[i];
                   }
               }
           }
       }
       for(Mask s:bad){
           int k=0;
           for(Mask a=s;a&&k<low;a&=a-1)k+=size_of(a&cand[first(a)]);
           if(!k)return false;
           if(k<low){low=k;row=s;pivot=-1;}
       }
       for(Mask a=pivot<0?row:bit(pivot);a;a&=a-1){
           int i=first(a);
           for(Mask b=cand[i]&(pivot<0?a:partners);b;b&=b-1){
               int j=first(b);
               Mask e=bit(i)|bit(j);
               Graph hh=h;
               link(hh,i,j);
               vector<Mask> later;
               for(Mask s:bad)if((s&e)!=e)later.push_back(s);
               if(complete(hh,later,ban))return true;
               link(ban,i,j);
           }
       }
       return false;
   }
   void choices(const Graph& h,Mask in,Mask out,vector<Mask>& bad){
       if(size_of(in&F)>=2)return;
       Mask q=0;
       for(Mask b:t)if(!(b&in)){
           Mask c=b&~out;
           if(!c)return;
           if(!q||size_of(c)<size_of(q))q=c;
       }
       if(!q){bad.push_back(in);return;}
       for(Mask a=q;a;a&=a-1) {
           int i=first(a);
           choices(h,in|bit(i),out|h[i],bad);
       }
   }
   void begin(int k,const Graph& h){
       if(done)return;
       if(k==3){
           vector<Mask> bad;
           choices(h,0,0,bad);
           done=complete(h,bad,Graph{});
           return;
       }
       int p=order[k];
       visit(k,p,h,reject[p],Graph{});
   }
   // At this stage only contacts from mates of p to R can
   // invalidate a row. Do not ban further such edges at completion.
   void visit(int k,int p, const Graph& h,const vector<Mask>& bad,Graph ban){
       if(done)return;
       stats.nodes++;
       if(bad.empty()){
           if(k==0)stats.one++;
           if(k==1)stats.two++;
           if(!Search::strict(h,n))return;
           begin(k+1,h);
           return;
       }
       Graph e{};
       for(Mask a=wing(p);a;a&=a-1){
           int i=first(a);
           Mask d=bit(i);
           for(int w=0;w<3;w++)d|=neighbours(h,d);
           int val=0;
           for(Mask f=h[i]&~(wing(p)|bit(p));f;f&=f-1){
               int j=first(f);
               for(Mask u:t)if(u&bit(j))val++;
           }
           if(val>=5 || size_of(h[i])>=6)continue;
           e[i]=R&~(d|ban[i]);
           for(Mask q=e[i];q;q&=q-1){
               int j=first(q);
               int r=0;
               for(Mask u:t)r+=bool(u&bit(j));
               if(val+r>5 || r>2 || ((h[j]&F) && size_of(h[j])>=6))e[i]&=~bit(j);
           }
       }
       int low=99;
       Mask row=0;
       for(Mask s:bad){
           int num=0;
           for(Mask a=s&wing(p);a;a&=a-1)num+=size_of(s&e[first(a)]);
           if(!num)return;
           if(num<low){low=num;row=s;}
       }
       for(Mask a=row&wing(p);a;a&=a-1){
           int i=first(a);
           for(Mask b=row&e[i];b;b&=b-1){
               int j=first(b);
               Mask z=bit(i)|bit(j);
               Graph hh=h;
               link(hh,i,j);
               vector<Mask> sub;
               for(Mask s:bad)if((s&z)!=z)sub.push_back(s);
               visit(k,p,hh,sub,ban);
               if(done)return;
               link(ban,i,j);
           }
       }
   }
   Support(int shape,const Graph& graph):g(graph),shape(shape){
       ++stats.marks;
       int m=0;
       for(int i=0;i<n;i++)for(Mask a=g[i]&(bit(i)-1);a;a&=a-1){
           int j=first(a);Mask z=g[i]&g[j]&(bit(j)-1);
           if(z)t[m++]=z|bit(i)|bit(j);
       }
       assert(m==10);
       for(Mask w:t)for(Mask a=w;a;a&=a-1){
           int i=first(a);b0[i]|=w&~bit(i);mult[i]++;
       }
       for(int i=0;i<3;i++){
           Mask a=F&~bit(i);
           colours(i,a,neighbours(g,a)|bit(i));
       }
       sort(order.begin(),order.end(),[&](int a,int b){return reject[a].size()>reject[b].size();});
       stats.start++;
       begin(0,g);
       if(done){
           cout<<shape;for(int i=0;i<n;i++)cout<<" "<<g[i];cout<<"\n";
       }
   }
};
// Complete the graph inside R, then all contacts at F.
struct Mark10{
    int shape;
    Graph base{};
    Mask t[10]{};
    Mask once=0;
    set<Graph> seen,assigned;
    void tri(int k,int a,int b,int c){
       link(base,a,b);link(base,b,c);link(base,c,a);
       t[k]=bit(a)|bit(b)|bit(c);
    }
    void assignments(const Graph& g,Mask in,Mask out,Mask& ever){
        for(int k=6;k<10;k++)if(!(t[k]&in)) {
            for(Mask a=t[k]&~out;a;a&=a-1){
                int j=first(a);
                assignments(g,in|bit(j),out|g[j],ever);
            }
            return;
        }
        ever|=in;
    }
    Graph marked(const Graph& g){
        Graph h=g;
        for(int i=0;i<3;i++)h[i]|=bit(i);
        return key(h,n);
    }
    void choose(const Graph& g){
        if(!assigned.insert(marked(g)).second)return;
        ++stats.skeleton;
        Mask ever=0;
        assignments(g,F,neighbours(g,F),ever);
        if(!ever || ((R&~once)&~ever))return;
        bool enough=true;
        for(int i=0;i<3;i++){
           Mask a=g[i]&~base[i];
           if(!(a&R)&&size_of(a)<2)enough=false;
        }
        if(enough && Search::strict(g,n))Support check(shape,g);
        for(int i=0;i<3;i++)if(size_of(g[i])<6){
           Mask far=bit(i);
           for(int d=0;d<3;d++)far|=neighbours(g,far);
           for(Mask a=once&~far;a;a&=a-1){
               Graph h=g;
               link(h,i,first(a));
               choose(h);
           }
        }
    }
    void residual(const Graph& g){
        if(!seen.insert(marked(g)).second)return;
        ++stats.bare;
        choose(g);
        for(int i=15;i<n;i++){
            Mask far=bit(i);
            for(int d=0;d<3;d++)far|=neighbours(g,far);
            for(Mask a=R&~far&(bit(i)-1);a;a&=a-1){
                Graph h=g;
                link(h,i,first(a));
                residual(h);
            }
        }
    }
    explicit Mark10(int s):shape(s){
        for(int i=0;i<3;i++)
            for(int b=0;b<2;b++)tri(2*i+b,i,3+4*i+2*b,4+4*i+2*b);
        tri(6,15,16,17);tri(7,15,18,19);
        if(s==0){tri(8,20,21,22);tri(9,20,23,24);}
        if(s==1){tri(8,15,20,21);tri(9,22,23,24);}
        if(s==2){tri(8,16,20,21);tri(9,22,23,24);}
        for(int i=0;i<n;i++)if(size_of(base[i])==2)once|=bit(i);
        residual(base);
        stats.print();
    }
};
}
int main(){
   for(int s=0;s<3;s++)Mark10 z(s);
   assert(stats.open==0);
}
