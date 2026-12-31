// Larger generated Yu–Oh closures. Input from yu_large.py.
#define KS_COORDINATES_ONLY
#include "yu_positions.hpp"
m hit[25],unit=bit(24)-1;
int boundC,maxLeaves;
bool connectedOnly;
long long rootVisits;
struct Option {
 V v;
 int d;
 m used,ban;
};
vector<Option> allD,rootD,adjSingle[100];
m forbids[25];
Option G[Kmax];
struct Step{
 int x,t,p,q;
 m done,mates,neighbors;
 int min_support;
};
Step steps[Kmax];

V crossV(V a,V b){
 V v;
 for(int l=0;l<3;++l){
   int u=(l+1)%3,r=(l+2)%3;
   W z=W(a[u])*b[r]-W(a[r])*b[u];
   assert(-(W(1)<<62)<z&&z<(W(1)<<62));
   v[l]=I(z);
 }
 return normalize(v);
}
m incident(V v){
 m r=0;
 for(int i=0;i<25;++i)if(!dot(v,coord[i].v))r|=bit(i);
 return r;
}
void support_data(){
 init();
 for(int i=0;i<24;++i)each(j,seeds[i])hit[j]|=bit(i);
 for(int i=0;i<25;++i)for(int j=0;j<25;++j)if(!dot(coord[i].v,coord[j].v))forbids[i]|=bit(j);
 for(int d:D){
   assert(d<97);
   int deg=0,mixed=0;
   for(int a:D)if(!dot(coord[d].v,coord[a].v)){
      ++deg;if(coord[a].support&coord[d].support)++mixed;
   }
   assert(deg<=3&&mixed<=1&&popcount(coord[d].support)<=3);
   for(m s:coord[d].options[2]){
       Option o{coord[d].v,d,s,coord[d].support^s};
       allD.push_back(o);
       if(find(D0.begin(),D0.end(),d)!=D0.end())rootD.push_back(o);
   }
 }
 for(int d:D){
    V b=coord[d].v;

    for(int p=0;p<25;++p){
       V v=crossV(b,coord[p].v);
       m all=incident(v);
       if((all&Y)&~bit(p))continue;
       assert(!id.contains(v)||id.at(v)>=25);
       adjSingle[d].push_back({v,-1,bit(p),all^bit(p)});
    }
 }
}
struct Pick{m chosen,missed;};
vector<Pick> picks;
vector<pair<int,int>> me;
void options(){
    me.clear();picks.clear();
    for(int i=0;i<n;++i)each(j,M[i]&(bit(i)-1))me.emplace_back(i,j);
    for(m v=full;;--v){
       bool good=true;
       each(i,v)if(adj[i]&v){good=false;break;}
       if(good)for(int j=0;j<nt;++j)if(!(v&T[j])){good=false;break;}
       if(good){
          m missed=0;
          for(int i=0;i<int(me.size());++i)if(!(v&(bit(me[i].first)|bit(me[i].second))))missed|=bit(i);
          picks.push_back({v,missed});
       }
       if(!v)break;
    }
}

long long tested,forced_hist[13][40],loss[13][13][13],body_kills,none;
int maxForced;
// Mask of the 24 old choices surviving each independent selection.
void terminal(m req,m ban){
 ++attempted;
 if(popcount(req)>=4)for(auto [a,b,c]:ck)if((req&c)==m(c)&&
    find(pos,pos+n,a)!=pos+n&&find(pos,pos+n,b)!=pos+n){++skipped;return;}
 int r=popcount(req);
 ++tested;
 m palette=Z&~ban;
    m sm[Kmax]{},mm[32];
    for(int i=0;i<n;++i)each(j,support[i])sm[i]|=hit[j];
    for(int i=0;i<int(me.size());++i){
       auto [a,b]=me[i];m z=support[a]&support[b];assert(has_single_bit(z));
       mm[i]=hit[countr_zero(z)];
    }
    m all=0,miss[Kmax]{};
    for(auto [v,t]:picks){
       m ok=unit;
       each(i,t)ok&=mm[i];
       each(i,v)ok&=~sm[i];
       if(!ok)continue;
       all|=ok;
       each(i,full^v){miss[i]|=ok;}
    }
    int forced=0;
    for(int i=0;i<n;++i)if(!miss[i])++forced;
    each(i,palette)if(!(all&~hit[i]))++forced;

 int ca=12-popcount(all&4095),cb=12-popcount(all>>12);
 ++loss[r][ca][cb];
 if(ca)++body_kills;
 ++forced_hist[r][forced];
 maxForced=max(maxForced,forced);
 if(!all)++none;
}


struct BoundOption{
    Option z;
    int type;

};
int lastFinite;
vector<BoundOption> finite_options;
vector<vector<int>> nextFinite;
m finite_mask,needF;
bool onF[5000];
// The finite list contains fully supported rational triangles,
// every D position, and all their mates at old supports.
void load_F(){
  int n;cin>>n;assert(n==88);
  for(int j=0;j<n;++j){
     V a[3];
     for(V& v:a){
        cin>>v[0]>>v[1]>>v[2];
        assert(cin&&v==normalize(v));
        int d=put(v);assert(25<=d&&d<5000);
        onF[d]=true;
     }
     assert(!dot(a[0],a[1])&&!dot(a[1],a[2])&&!dot(a[2],a[0]));
  }
  int u=coord.size();
  for(int d=25;d<u;++d){
     each(p,coord[d].support)cross_at(d,p);
  }
  lastFinite=coord.size();
  assert(lastFinite<5000);
  for(int d=25;d<lastFinite;++d){
     for(int t=1;t<=2;++t)for(m s:coord[d].options[t]){
       Option o{coord[d].v,d,s,coord[d].support^s};
       finite_options.push_back({o,t});
     }
  }
  nextFinite.resize(lastFinite);
  for(int d=25;d<lastFinite;++d)for(int j=0;j<int(finite_options.size());++j)
     if(!dot(coord[d].v,finite_options[j].z.v))nextFinite[d].push_back(j);
  cerr<<"finite "<<lastFinite<<" options "<<finite_options.size()<<endl;
}
void mark_finite(m typed){
   m some=typed;
   for(int i=0;i<n;++i)if(kind[i])some|=bit(i);
   needF=0;
   for(int j=0;j<nt;++j)if(!(T[j]&~some)){

      needF|=T[j];
   }
   finite_mask=typed|needF;
   each(i,typed|needF)finite_mask|=M[i];
}

// A finite member is tried directly using its precomputed contacts.
// An unrestricted member follows the construction of 049zh.
void place_fast(int h,m req,m ban){
 ++nodes;
 if(h==n){terminal(req,ban);return;}
 const Step& z=steps[h];
 int x=z.x;
 auto use=[&](const Option& u){
    if((needF&bit(x))&&(u.d<0||!onF[u.d]))return;
    if((u.used&ban)||(u.ban&req)||popcount(u.used)<z.min_support)return;
    m left=req|(u.used&C);
    if(popcount(left)>boundC)return;
    each(i,z.neighbors){
       if(bool(u.used&support[i])!=bool(z.mates&bit(i)))return;
    }
    each(i,z.done&~z.neighbors){
       if(!dot(u.v,G[i].v)||u.v==G[i].v)return;
    }
    each(i,z.neighbors)if(i!=z.p&&i!=z.q&&dot(u.v,G[i].v))return;
    pos[x]=u.d;support[x]=u.used;G[x]=u;
    place_fast(h+1,left,ban|u.ban);
 };
 if(finite_mask&bit(x)){
   m earlier=z.neighbors&finite_mask;
   if(earlier){
      int d=G[countr_zero(earlier)].d;
      assert(25<=d&&d<lastFinite);
      for(int j:nextFinite[d]){
         auto& a=finite_options[j];
         if(a.type!=z.t)continue;
         if(z.p>=0&&dot(a.z.v,G[z.p].v))continue;
         if(z.q>=0&&dot(a.z.v,G[z.q].v))continue;
         use(a.z);
      }
      return;
   }
   if(z.t==1){
      for(auto& a:finite_options){
         if(a.type!=1)continue;
         if(z.p>=0&&dot(a.z.v,G[z.p].v))continue;
         if(z.q>=0&&dot(a.z.v,G[z.q].v))continue;
         use(a.z);
      }
      return;
   }
 }
 if(z.p<0){
    assert(z.t==2);
    ++rootVisits;
    for(const auto& a:(h?allD:rootD))use(a);
    return;
 }
 const Option& first=G[z.p];
 if(z.q<0){
    if(z.t==2){
       for(const auto& a:allD)if(!dot(first.v,a.v))use(a);
    }else{
       assert(z.t==1);
       m allowed=z.mates?first.used:Z&~first.used;
       each(i,first.used)allowed&=~forbids[i];
       allowed&=~ban;
       if(first.d>=0&&first.d<97){
          for(const auto& a:adjSingle[first.d])if(a.used&allowed)use(a);
       }else{
          each(p,allowed){
             V v=crossV(first.v,coord[p].v);
             m all=incident(v);
             if((all&Y)&~bit(p))continue;
             use({v,-1,bit(p),all^bit(p)});
          }
       }
    }
    return;
 }
 V v=crossV(first.v,G[z.q].v);
 if(z.t==2){
    auto it=id.find(v);
    if(it==id.end()||it->second<25)return;
    int d=it->second;
    for(m s:coord[d].options[2])use({v,d,s,coord[d].support^s});
 }else{
    m all=incident(v);
    if(!z.t){
       if(!(all&Y))use({v,-1,0,all});
    }else{
       m base=all&Y;
       if(!base){each(p,all)use({v,-1,bit(p),all^bit(p)});}
       else if(has_single_bit(base))use({v,-1,base,all^base});
    }
 }
}

// Degree two within Q is allowed at most maxLeaves times.
// In 049zn maxLeaves is zero.
void type_fast(int count,int leaves,m typed){
 if(count<n){
    int d=popcount(M[count]),v=popcount(adj[count]);
    for(int t=min(d,2);t<=2;++t){
       int b=leaves+(v+t<3);
       if(b>maxLeaves)continue;
       if(t==2&&(popcount(adj[count]&typed)>3||popcount(M[count]&typed)>1))continue;
       kind[count]=t;
       type_fast(count+1,b,t==2?(typed|bit(count)):typed);
    }
    return;
 }
 each(i,typed)if(popcount(adj[i]&typed)>3||popcount(M[i]&typed)>1)return;
 mark_finite(typed);
 m done=0;
 for(int h=0;h<n;++h){
    int best=-1;
    each(i,full^done){
       int d=popcount(adj[i]&done);
       if(d+kind[i]<2)continue;
       int cost=d>=2?8:(M[i]&done)?6:(adj[i]&typed&done)&&kind[i]==2?5:d?3:1;
       if((finite_mask&bit(i))&&(adj[i]&finite_mask&done))cost=7+(d>=2?2:0);
       int score=100*cost+20*kind[i]+5*popcount(adj[i]&finite_mask)+popcount(adj[i]);
       if(score>best){best=score;order[h]=i;}
    }
    if(best<0)return;
    int v=order[h];
    m nbr=adj[v]&done;
    int p=nbr?countr_zero(nbr):-1;
    int q=popcount(nbr)>=2?countr_zero(nbr^bit(p)):-1;
    steps[h]={v,kind[v],p,q,done,M[v]&done,nbr,popcount(M[v])};
    done|=bit(v);
 }
 ++structures;
 place_fast(0,0,0);
}

long long graphs_seen,mixtures;
void pattern(){
 m covered=0;
 for(int i=0;i<n;++i)covered|=M[i];
 for(int i=0;i<nt;++i)covered|=T[i];
 if(covered!=full)return;
 for(int i=0;i<n;++i){
    if(popcount(M[i])>3)return;
    if(popcount(M[i])>=2){
       int c=0;
       each(j,M[i])if(popcount(M[j])>=2)++c;
       if(c>1)return;
    }
 }
 ++mixtures;
 options();
 type_fast(0,0,0);
}
void graph_fast(const string& s){
    int k=s[0]-63;
    if(k!=n)return;
    ++graphs_seen;
    int b=0;
    fill_n(adj,n,0);nt=0;
    for(int j=0;j<k;++j)for(int i=0;i<j;++i,++b){
       if(!((s[1+b/6]-63)&bit(5-b%6)))continue;
       each(t,adj[i]&adj[j]){assert(nt<Kmax);T[nt++]=bit(i)|bit(j)|bit(t);}
       adj[i]|=bit(j);adj[j]|=bit(i);
    }
    if(connectedOnly){
       m reach=1;for(int step=0;step<n;++step)each(i,reach)reach|=adj[i];
       if(reach!=full)return;
    }
    vector<pair<int,int>> eligible;
    m fixed[Kmax]{};
    for(int i=0;i<n;++i)each(j,adj[i]&(bit(i)-1))if(!(adj[i]&adj[j])){
       if(has_single_bit(adj[i])||has_single_bit(adj[j])){
          fixed[i]|=bit(j);fixed[j]|=bit(i);
       }else eligible.emplace_back(i,j);
    }
    if(!maxLeaves)for(int i=0;i<n;++i){
       int c=0;
       each(j,adj[i])if(has_single_bit(adj[j]))++c;
       if(c>1)return;
    }
    assert(eligible.size()<31);
    for(m x=0;x<bit(eligible.size());++x){
       copy_n(fixed,n,M);
       each(j,x){
          auto [a,b]=eligible[j];M[a]|=bit(b);M[b]|=bit(a);
       }
       pattern();
    }
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 assert(argc>=2);
 n=atoi(argv[1]);assert(2<=n&&n<=14);full=bit(n)-1;
 maxLeaves=argc>2?atoi(argv[2]):0;
 boundC=argc>3?atoi(argv[3]):18-n;
 connectedOnly=argc>4?atoi(argv[4]):false;

 support_data();load_F();
 string s;
 long long last=0;
 while(cin>>s){
    graph_fast(s);
    if(nodes-last>=100000000){last=nodes;cerr<<s<<" "<<graphs_seen<<" "<<nodes<<" "<<attempted<<" "<<none<<endl;}
 }
 for(int r=0;r<=12;++r){
   for(int a=0;a<=12;++a)for(int b=0;b<=12;++b)
      if(loss[r][a][b])cout<<"L "<<r<<" "<<a<<" "<<b<<" "<<loss[r][a][b]<<"\n";
   for(int j=0;j<40;++j)if(forced_hist[r][j])cout<<"F "<<r<<" "<<j<<" "<<forced_hist[r][j]<<"\n";
 }
 cerr<<"graphs "<<graphs_seen<<" mixed "<<mixtures<<" structures "<<structures<<" nodes "<<nodes<<" roots "<<rootVisits<<" final "<<attempted<<" P19 "<<skipped<<" checked "<<tested<<" body "<<body_kills<<" none "<<none<<" max forced "<<maxForced<<endl;
}
