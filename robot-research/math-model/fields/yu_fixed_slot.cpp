#define KS_EXTRA_BASES
#ifdef KS_STAR_MARKS
#include "yu_marks.cpp"
#else
#include "yu_walk.cpp"
#endif
ll anch=0,grid[20]{},skippedSets[20]{};
enum {MARK=1,CONTACT=2,MATE=4,LAST=8,HAS_D=32,CAN_D=64};
// Flags are unioned over the fully supported outside bases.
// CONTACT, MATE, LAST are the short-list tests of 049zt §3.
// HAS_D and CAN_D record a present or possible double support.
struct Anchor {
 int x,y,z,flags[90]{};
 vector<int> optional;
 bool two(int v){return popcount(coord[v].support&P)>=2;}
 int prepare(){
    int always=0;
    List present={y,z};
    if(two(y)||two(z))always|=MARK|HAS_D;
    else for(int v:{y,z}){
       int r=cross_at(v,countr_zero(coord[v].support&P));
       present.push_back(r);if(two(r))optional.push_back(r);
    }
    if(!optional.empty())always|=CAN_D|LAST;
    List need;
    each(p,P){
       int v=cross_at(x,p);if(v<25||v==y||v==z)continue;
       each(q,coord[v].support&P){
          int r=cross_at(v,q);if(r<25)continue;
          if(two(r))always|=LAST;
          need.push_back(r);
       }
    }
    for(int i=0;i<(int)F.size();++i){
       int g=0;
       for(int a:F[i]){
          if(in(present,a))g|=MARK;
          if(two(a))g|=HAS_D;
          if(a==y||a==z)continue;
          if(!dot(coord[a].v,coord[x].v))g|=CONTACT;
          for(int r:need)if(!dot(coord[a].v,coord[r].v)){g|=LAST;break;}
          each(p,coord[a].support&P){
             int t=cross_at(a,p);
             if(two(t))g|=CAN_D;
             if(!dot(coord[x].v,coord[t].v))g|=MATE;
          }
       }
       flags[i]=g;
    }
    return always;
 }
 void submit(List L,int g){
    int r=budget-L.size();
    if(r<0)return;
    ++grid[r];
    if(!marks){
       if(!r&&!(g&HAS_D)){++skippedSets[r];return;}
       if(r==1&&!(g&(HAS_D|CAN_D))){++skippedSets[r];return;}
       if(!(g&CONTACT)&&(!r||(r==1&&!(g&MATE))||
          (r==2&&!(g&(MATE|LAST))))){
          ++skippedSets[r];return;
       }
    }
    sort(L.begin(),L.end());if(unions.insert(L).second)begin_set(L);
 }
 // A basis skipped because it adds no ray can still certify
 // the anchoring condition. The second pass handles that case.
 bool covered(const List& L){
    for(int i=0;i<(int)F.size();++i)if(flags[i]&MARK){
       auto [a,b,c]=F[i];if(in(L,a)&&in(L,b)&&in(L,c))return true;
    }
    return false;
 }
 void collect(const List& L,int j,int g){
#ifdef KS_COVERED_MARK
    if(g&MARK)return;
    if(covered(L))submit(L,g);
#else
    if(g&MARK)submit(L,g);
    else for(int w:optional)if((int)L.size()<budget){
       List K=L;assert(!in(K,w));K.push_back(w);submit(move(K),g|HAS_D);
    }
#endif
    if((int)L.size()>=budget)return;
    for(int i=j;i<(int)F.size();++i){
       int n=L.size();
       for(int a:F[i])if(!in(L,a))++n;
       if(n>budget||n==(int)L.size())continue;
       List h=L;
       for(int a:F[i])if(!in(h,a))h.push_back(a);
       collect(h,i+1,g|flags[i]);
    }
 }
};
// Try the anchored position in W and the old support of the
// opposite position. Use one image under the stabilizer of P.
void anchors(){
 vector<int> perm;
 for(int j=0;j<24;++j){
    m r=0;each(i,P)r|=bit(perm25[j][i]);
    if(r==P)perm.push_back(j);
 }
 set<Triple> rep;
 for(int y=25;y<Wlim;++y)if(coord[y].support&P)each(q,P){
    int z=cross_at(y,q);if(z<25)continue;
    int x=cross_at(y,z);if(x<25||(coord[x].support&P))continue;
    ready(y);ready(z);ready(x);
    Triple key={x,min(y,z),max(y,z)};
    for(int f:perm){
       int a=coord[x].image[f],b=coord[y].image[f],c=coord[z].image[f];
       key=min(key,Triple{a,min(b,c),max(b,c)});
    }
    rep.insert(key);
 }
 for(auto [x,y,z]:rep){
    ++anch;unions.clear();
    List K{x,y,z};clean(K);
    Anchor A{x,y,z};int g=A.prepare();A.collect(K,0,g);
 }
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);setup();
 int c=argc>1?atoi(argv[1]):4;
 int index=argc>2?atoi(argv[2]):-1;
 assert(4<=c&&c<=(marks?5:8));
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;
    if(index>=0&&j!=index)continue;
    P=Y|(C0<<13);budget=(marks?15:18)-c;
    F.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    clock_t tt=clock();
    anchors();
    cout<<c<<" "<<j<<" "<<C0<<" "<<anch<<" "<<total(grid)<<" "<<total(skippedSets)<<" "<<total(initial)<<" "<<total(visits)
        <<" "<<total(extensions)<<" "<<total(paths)<<" "<<total(options)<<" "<<complete;
    report();
    cout<<" "<<wrong<<" "<<skck<<" "<<stale
        <<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<18;i++)if(grid[i])cerr<<i<<" "<<grid[i]<<" "<<skippedSets[i]<<" "<<visits[budget-i]<<" "<<paths[budget-i]<<endl;
}
