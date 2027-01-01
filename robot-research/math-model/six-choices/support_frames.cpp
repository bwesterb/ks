#include "squared_intervals.hpp"
#include <iostream>
#include <bit>
#include <vector>
#include <array>
#include <cstdlib>
#include <algorithm>
#include <ctime>
using namespace std;
using cosine::bit;
using cosine::Mask;
// N and T are the final ray and basis counts. The current graph g
// uses n vertices. Labels 0..5 denote the given independent set.
// Vertices 6..5+k are the supports with at least two centres.
int T,N,n,k,orphans,cap;
Mask g[31]{};
#include "support_paths.hpp"

int low(Mask x){return countr_zero(x);}
int wt(Mask x){return popcount(x);}
constexpr Mask chosen=63;
void edge(int x,int y){g[x]^=bit(y);g[y]^=bit(x);}
void triangle(int x,int y,int z){edge(x,y);edge(y,z);edge(z,x);}
Mask banned(int i){
    Mask a=g[i]|bit(i);
    for(Mask q=g[i];q;q&=q-1)a|=g[low(q)];
    Mask b=a;
    for(Mask q=a;q;q&=q-1)b|=g[low(q)];
    return b;
}
long long visits,passed,assignments,frames,roots,nodes,rows,terminal,leaves;
// Partial matching among the nonsingleton supports at one centre.
// Each matched pair of supports is a required basis with the centre.
struct Match {
    int size=0;
    array<int,2> pair[2]{};
};
vector<Match> opts[6];
void matching(int i,Mask left,Match m){
    if(!left){opts[i].push_back(m);return;}
    int x=low(left);left&=left-1;
    matching(i,left,m);
    for(Mask q=left;q;q&=q-1){
        int y=low(q);
        Match t=m;
        assert(t.size<2);
        t.pair[t.size++]={x,y};
        matching(i,left^bit(y),t);
    }
}
int num(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
// At an induced projected right angle R(c,a,b), the absolute overlap
// of a and b is strictly smaller than both overlaps with c.
struct Order {
    Mask small[15]{};
    bool impose(int hi,int lo){
        if(small[lo]&bit(hi))return false;
        Mask z=small[lo]|bit(lo);
        for(int w=0;w<15;w++)if(w==hi || (small[w]&bit(hi)))small[w]|=z;
        return true;
    }
    bool check(int c,const Match& m){
        for(int i=0;i<m.size;i++){
            auto [x,y]=m.pair[i];
            assert((g[x]&g[y])==bit(c));
            for(Mask h=g[x];h;h&=h-1)
                if(g[low(h)]&g[y])return false;
            for(Mask u=g[x]&chosen&~bit(c);u;u&=u-1)
                for(Mask v=g[y]&chosen&~bit(c);v;v&=v-1){
                    int a=low(u),b=low(v),d=num(a,b);
                    assert(a!=b);
                    if(!impose(d,num(a,c))||!impose(d,num(b,c)))return false;
                }
        }
        return true;
    }
};
using Bi=array<int,6>;
// Under a permutation, position i receives the old centre p[i].
// The table mask converts old support masks to their new labels.
struct Sym{
    Bi p;
    int mask[64]{};
};
vector<Sym> action;
int code[6]{};
Match here[6];
int signature(const Match& t,const Sym& x){
    int a=0,b=0;
    for(int h=0;h<t.size;h++){
        auto [i,j]=t.pair[h];
        int u=x.mask[g[i]&chosen],v=x.mask[g[j]&chosen];
        b=a;a=(min(u,v)<<6)+max(u,v);
    }
    return ((2-t.size)<<24)+(min(a,b)<<12)+max(a,b);
}
// Compare only entries whose source matching is already known.
bool canonical(int c){
    code[c]=signature(here[c],action[0]);
    for(auto& sym:action){
        for(int a=0;a<=c;a++){
            if(sym.p[a]>c)break;
            int k=signature(here[sym.p[a]],sym);
            if(k<code[a])return false;
            if(k>code[a])break;
        }
    }
    return true;
}
void symmetries(){
    action.clear();
    bool known[64]{};
    for(int i=6;i<6+k;i++)known[g[i]]=true;
    Bi p{0,1,2,3,4,5};
    do{
        Sym sym;
        sym.p=p;
        for(int y=1;y<=63;y++){
            for(int i=0;i<6;i++)if(y&bit(p[i]))sym.mask[y]|=bit(i);
        }
        bool ok=true;
        for(int i=6;i<6+k;i++)if(!known[sym.mask[g[i]]])ok=false;
        if(ok)action.push_back(sym);
    }while(next_permutation(p.begin(),p.end()));
    assert(!action.empty());
}

int r[31],need[31];
Mask bs[20],home[31],frame;
#include "support_wedges.hpp"
#include "support_edges.hpp"
// Insert the triangle temporarily, checking the sign equations
// exactly as when adding an extra edge. All bases are now present.
void try_axes(int a,int b,int c){
    ++frames;
    frame=bit(a)|bit(b)|bit(c);
    auto point=signs.p;
    bool valid=signs.extend(a,b);
    edge(a,b);
    if(valid)valid=signs.extend(b,c);
    edge(b,c);
    if(valid)valid=signs.extend(a,c);
    edge(a,c);
#ifdef CROSS
    assert(valid==paths<30>());
#endif
    if(!valid){
        signs.rollback(point);
        triangle(a,b,c);
        return;
    }
    int m=0;
    for(int i=0;i<n;i++)home[i]=0;
    for(int i=0;i<n;i++)for(Mask q=g[i]&(bit(i)-1);q;q&=q-1){
        int j=low(q);
        Mask z=g[i]&g[j]&(bit(j)-1);
        if(z){
            int h=low(z);
            assert(has_single_bit(z)&&m<T);
            bs[m]=bit(i)|bit(j)|z;
            home[i]|=bit(m);home[j]|=bit(m);home[h]|=bit(m);m++;
        }
    }
    assert(m==T);
    for(int i=0;i<n;i++)r[i]=wt(home[i]);
    bool ok=true;
    for(int i=0;i<n;i++){
        int z=0;
        for(Mask q=g[i];q;q&=q-1)z+=r[low(q)]>=2;
        need[i]=2*r[i]+int(r[i]==1||z<=1);
        if(need[i]>n-19||r[i]>T-10)ok=false;
    }
    if(ok){
        ++roots;
        Find x;
        if(x.work({},0)){
            ++leaves;
            cout<<"unresolved "<<n<<" "<<frame;
            for(int i=0;i<n;i++)cout<<" "<<g[i];
            cout<<endl;
            exit(2);
        }
    }
    signs.rollback(point);
    triangle(a,b,c);
}
// Every point with zero support must be an axis of the miss.
// All other axes can be chosen among the noncentres in g.
void axes(){
    assignments++;
    assert(n+orphans==N);
    for(int i=0;i<6;i++)if(wt(g[i])>N-19||!g[i])return;
    n=N;
    if(!signs.start()){n=N-orphans;return;}
    Mask later[31]{};
    for(int i=6;i<n;i++)later[i]=(bit(n)-bit(i+1))&~banned(i);
    for(int i=orphans==3?n-3:6;i<n;i++){
        for(Mask q=later[i];q;q&=q-1){
            int j=low(q);
            for(Mask v=later[i]&later[j];v;v&=v-1){
                int h=low(v);
                if((bit(n)-bit(n-orphans))&~(bit(i)|bit(j)|bit(h)))continue;
                try_axes(i,j,h);
            }
        }
    }
    n=N-orphans;
}
// Bases on two singleton supports are determined up to labelling by
// their number at each centre. Add them in nondecreasing centre order.
void spare(int start,int left){
    if(!left){axes();return;}
    for(int c=start;c<6;c++)if(wt(g[c])+2<=N-19){
        triangle(c,n,n+1);
        n+=2;spare(c,left-1);
        n-=2;
        triangle(c,n,n+1);
    }
}
// The partial graph has a centre-to-support edge for each
// incidence and an edge per match. A still unpaired incidence
// takes one fresh singleton partner.
void finish(int count){
    visits++;
    if(!paths<21>())return;
    ++passed;
    int t=n;
    for(int c=0;c<6;c++){
        for(Mask q=g[c];q;q&=q-1){
            int y=low(q);
            if(g[c]&g[y])continue;
            edge(n,c);edge(n,y);n++;
        }
    }
    spare(0,T-1-count);
    while(n>t){
        --n;
        for(Mask q=g[n];q;q&=q-1)edge(n,low(q));
    }
}
int min_needed[7];
void create(int c,int count,Order order){
    if(count+min_needed[c]>T-1)return;
    if(c==6){finish(count);return;}
    for(auto& m:opts[c]){
        int use=wt(g[c])-m.size;
        if(use>cap||use+count+min_needed[c+1]>T-1)continue;
        Order v=order;
        if(!v.check(c,m))continue;
        here[c]=m;
        if(!canonical(c))continue;
        for(int i=0;i<m.size;i++)edge(m.pair[i][0],m.pair[i][1]);
        create(c+1,count+use,v);
        for(int i=0;i<m.size;i++)edge(m.pair[i][0],m.pair[i][1]);
    }
}
int main(int argc,char** argv){
    assert(argc==2);
    T=stoi(argv[1]);
    assert(T>=12 && T<=20);
    int id=0;
    while(cin>>N>>orphans>>k){
        ++id;
        assert(26<=N&&N<=30&&k<=15&&orphans<=3);
        n=6+k;
        cap=min((N-19)/2,T-10);
        fill(g,g+31,0);
        for(int i=6;i<n;i++){
            Mask w;cin>>w;
            for(;w;w&=w-1)edge(i,low(w));
        }
        assert(cin);
        for(int i=6;i<n;i++){
            assert(wt(g[i])>=2 && !(g[i]&~chosen));
            for(int j=6;j<i;j++)assert(wt(g[i]&g[j])<=1);
        }
        for(int i=5;i>=0;i--){
            opts[i].clear();matching(i,g[i],Match{});
            min_needed[i]=min_needed[i+1]+max(1,(wt(g[i])+1)/2);
        }
        symmetries();
        create(0,0,Order{});
        cerr<<id<<" time "<<clock()*1./CLOCKS_PER_SEC
            <<" match "<<visits<<" signs "<<passed<<" complete "<<assignments
            <<" axes "<<frames<<" roots "<<roots<<" nodes "<<nodes
            <<" rows "<<rows<<" terminal "<<terminal<<" residual "<<leaves<<endl;
    }
    assert(cin.eof()&&cout.good());
}
