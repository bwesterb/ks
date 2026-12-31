// Enumerate the rays generated from Y and terminal completions,
// then retain only cases needing an outside assignment test.
#include "yu_positions.hpp"

// The required C positions and the set of new rays determine
// every one of the recorded supports. Forget the discovery order.
using Key=array<int,Kmax+1>;
struct Hash{
 size_t operator()(const Key& k)const{
    uint64_t h=0;
    for(auto x:k)h=(h^(x+12345671U))*0x9e3779b97f4a7c15ULL;
    return h;
 }
};
unordered_set<Key,Hash> seen;
bool fresh(m require){
    ++attempted;
    Key best{};best[0]=numeric_limits<int>::max();
    for(int i=0;i<n;++i)ready(pos[i]);
    for(int j=0;j<24;++j){
       Key a{};
       for(int i=0;i<n;++i)a[i]=coord[pos[i]].image[j];
       sort(a.begin(),a.begin()+n);
       if(a>best)continue;
       each(i,require)a[Kmax]|=bit(perm25[j][i]);
       if(a<best)best=a;
    }
    return seen.insert(best).second;
}


long long silent_filtered=0;int qmax_kept=0;long long qstats[16][16],fail[16][16],omission[16][4];
int qmax=0,qmin=1000;
// req and ban record C positions forced present and absent.
void terminal(m req,m ban){
    if(!fresh(req))return;
    if(popcount(req)>=4)for(auto [a,b,c]:ck)if((req&c)==m(c)&&
       find(pos,pos+n,a)!=pos+n&&find(pos,pos+n,b)!=pos+n){++skipped;return;}
    int g=nt;
    for(int i=0;i<n;++i)g+=popcount(M[i]&(bit(i)-1));
    int r=popcount(req);
    ++qstats[g][r];
    m palette=(Z&~ban)|(full<<25);
    vector<m> choices;
    for(m S:seeds){
       m ok=0;
       for(int i=0;i<n;++i)if(!(S&support[i]))ok|=bit(i);
       for(m v=ok;;v=(v-1)&ok){
          bool good=true;
          each(i,v)if(adj[i]&v){good=false;break;}
          if(good)for(int j=0;j<nt;++j)if(!(v&T[j])){good=false;break;}
          if(good)each(i,full^v){
             each(j,M[i]&(bit(i)-1)&~v)if(!(support[i]&support[j]&S)){
                good=false;break;
             }
             if(!good)break;
          }
          if(good)choices.push_back((S&~ban)|(v<<25));
          if(!v)break;
       }
    }
    int q=choices.size();
    qmax=max(qmax,q);qmin=min(qmin,q);
    // Test the omission guarantee of 049zf before solving any
    // further labelling problem.
    int h=min(14-n,18-n-r);
    bool both=true,one=true;
    m remote[31]{};m any=0;
    for(m c:choices){
       m u=palette^c;any|=u;
       each(i,u)remote[i]|=u;
    }
    each(i,palette)if(remote[i]!=palette){both=false;break;}
    one=any==palette;
    int miss=both?3:one?2:q?1:0;
    ++omission[g][miss];
    if(h<3*miss)return;

    m active=0;
    for(int i=0;i<nt;++i)active|=T[i];
    for(int i=0;i<n;++i)active|=M[i];
    // If a generated ray lies on no new basis, try setting all
    // such rays to zero before taking the omission family.
    if(h<=9&&active!=full){
       fill_n(remote,31,0);
       for(m c:choices)if(!(c&((full^active)<<25))){
          m u=palette^c;
          each(i,u)remote[i]|=u;
       }
       bool miss_two=true;
       each(i,palette)if(remote[i]!=palette){miss_two=false;break;}
       if(miss_two){++silent_filtered;return;}
    }
    qmax_kept=max(qmax_kept,q);
    ++fail[g][r];
    {
       assert(q>0&&q<=128);
       cout<<n<<" "<<req<<" "<<ban<<" "<<q<<"\n";
       for(int i=0;i<n;++i){
          auto [x,y,z]=coord[pos[i]].v;
          cout<<x<<" "<<y<<" "<<z<<"\n";
       }
       for(m s:choices)cout<<s<<" ";
       cout<<"\n";
    }
}
bool use_pattern(){return true;}
bool use_types(){return generated==n;}
bool affordable(m){return true;}
void finish(m,m req,m ban){terminal(req,ban);}

int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==2);
    n=atoi(argv[1]);assert(3<=n&&n<=5);full=bit(n)-1;
    init();
    for(int i=0;i<25;++i){
       auto [x,y,z]=coord[i].v;
       cout<<x<<" "<<y<<" "<<z<<"\n";
    }
    string s;
    while(cin>>s)graphs(s);
    cerr<<"structures "<<structures<<" nodes "<<nodes<<" positions "<<coord.size()<<" attempted "<<attempted<<" unique "<<seen.size()<<" P19 "<<skipped<<" silent "<<silent_filtered<<" qmax_kept "<<qmax_kept<<" qmin "<<qmin<<" qmax "<<qmax<<"\n";
    for(int g=2;g<=10;++g){
       long long total=0;
       for(int r=0;r<=12;++r)total+=qstats[g][r];
       if(!total)continue;
       cerr<<"g "<<g<<" total "<<total<<" left";
       for(int r=0;r<=12;++r)cerr<<" "<<fail[g][r];
       cerr<<" avoid";
       for(int i=0;i<4;++i)cerr<<" "<<omission[g][i];
       cerr<<"\n";
    }
}
