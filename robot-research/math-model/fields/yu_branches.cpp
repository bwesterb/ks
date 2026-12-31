// Prescribe all bases through unsupported vertices before the walk.
#define KS_EXTRA_BASES
#ifdef KS_STAR_MARKS
#include "yu_marks.cpp"
#else
#include "yu_walk.cpp"
#endif

using Star=array<int,5>;
vector<Star> stars,usable;
ll shapes;
void combine(const List& L,int start){
 for(int i=start;i<(int)usable.size();++i){
    List K=L;
    for(int q:usable[i])if(!in(K,q))K.push_back(q);
    if((int)K.size()>budget)continue;
    sort(K.begin(),K.end());
    ++shapes;
    full_roots(K,0);
    combine(K,i+1);
 }
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);setup();
 int c=argc>1?atoi(argv[1]):4;
 assert(4<=c&&c<=(marks?5:8));
 int t;cin>>t;assert(t==120);
 while(t--){
    Star s;
    for(int& i:s){
       V v;cin>>v[0]>>v[1]>>v[2];
       assert(v==normalize(v));i=put(v);assert(i>=25);
    }
    stars.push_back(s);
 }
 int j=-1;m C0;
 while(cin>>C0){
    if(popcount(C0)!=c)continue;
    ++j;P=Y|(C0<<13);budget=(marks?15:18)-c;
    F.clear();unions.clear();usable.clear();
    for(auto T:allF){
      bool support=true;
      for(int q:T)if(!(coord[q].support&P))support=false;
      if(support)F.push_back(T);
    }
    for(auto s:stars){
       // Padding can supply an old neighbour to a former centre.
       bool ok=true;
       for(int i=1;i<=4;++i)if(!(coord[s[i]].support&P))ok=false;
       if(ok)usable.push_back(s);
    }
    clock_t tt=clock();
    combine({},0);
    cout<<c<<" "<<j<<" "<<C0<<" "<<shapes<<" "<<total(initial)<<" "<<total(visits)
        <<" "<<total(extensions)<<" "<<total(paths)<<" "<<total(options)<<" "<<complete;
    report();
    cout<<" "<<wrong<<" "<<skck<<" "<<stale
        <<" "<<coord.size()<<" "<<double(clock()-tt)/CLOCKS_PER_SEC<<endl;
 }
}
