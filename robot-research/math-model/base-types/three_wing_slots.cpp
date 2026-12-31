// Three wings through a forced one in ten geometric real bases.
// See 056bp4 for the bounds, conventions and command line.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
#include <cstdlib>
#include <ctime>
using std::array;
using std::vector;
using std::pair;
using std::min;
using std::max;
using Word=array<int,3>;
using Signature=array<int,7>;
constexpr int ANY=12;
constexpr int U=27;
constexpr int maxedges=189;
using Edges=std::bitset<maxedges>;
using Choices=std::bitset<2187>;
Choices byslot[21];
using Mask=unsigned;
int first(Mask x) { return __builtin_ctz(x); }
int count(Mask x){return __builtin_popcount(x);}
constexpr Mask bit(int i){return Mask(1)<<i;}
constexpr int group(int x){return x%3;}
constexpr int partner(int x){return 2*group(x)+((x/3)%2);}
constexpr bool obtuse(int a,int b){
    int d=(b-a+12)%12;
    return d>3 && d<9;
}
struct WordInfo {Word w;int n;};
vector<WordInfo> words;
int transform[24][41];

void make_words(){
    for(int a=0;a<=12;a++)for(int b=a;b<=12;b++)for(int c=b;c<=12;c++){
        auto possible=[](int x,int y){
            return y==12 || (obtuse(x,y)&&group(x)!=group(y));
        };
        if(!possible(a,b)||!possible(a,c)||!possible(b,c))continue;
        int n=(a!=12)+(b!=12)+(c!=12);
        words.push_back({{a,b,c},n});
    }
    assert(words.size()==41);
    for(int s=0;s<2187;s++){
        int r=s;
        for(int p=0;p<7;p++){
            byslot[3*p+r%3].set(s);
            r/=3;
        }
    }
    std::sort(words.begin(),words.end(),[](auto a,auto b){
        return a.n==b.n ? a.w<b.w : a.n>b.n;
    });
    std::map<Word,int> idx;
    for(int j=0;j<41;j++)idx[words[j].w]=j;
    for(int t=0;t<24;t++)for(int i=0;i<41;i++){
        Word w=words[i].w;
        for(int& x:w)if(x!=ANY)x=(12+t+((t>=12)?-x:x))%12;
        std::sort(w.begin(),w.end());
        transform[t][i]=idx.at(w);
    }
}

struct Stats {
    uint64_t raw=0,quoted=0,solve=0,nodes=0,tests=0,left=0;
    void print()const{
        printf("%llu %llu %llu %llu %llu %llu\n",
            (unsigned long long)raw,(unsigned long long)quoted,
            (unsigned long long)solve,
            (unsigned long long)nodes,(unsigned long long)tests,(unsigned long long)left);
        fflush(stdout);
    }
} stats;
int target=18;
uint64_t begin_key=1,end_key=0;

struct Shape {
    Signature sig;
    int occ[6]{},mult[12]{},need[6]{},base[6]{},bad=0;

    // Reflection and cyclic relabelling of the twelve projected directions.
    bool canonical()const{
        for(auto& row:transform){
            Signature v{};
            for(int i=0;i<7;i++)v[i]=row[sig[i]];
            std::sort(v.begin(),v.end());
            if(v<sig)return false;
        }
        return true;
    }
    // Minimum residual contact counts at pole v with two repairs or one.
    int two(int v)const{return occ[v]==3?25:occ[v]==1?29:27;}
    int one(int v)const{return 19-2*occ[v];}
    int offset(int v)const{return target-occ[v]-occ[v^1];}
    bool admissible(){
        for(int d:occ)if(!d || d>4)return false;
        int single[6]{};
        bad=0;
        for(int i=0;i<3;i++){
            int variation=0;
            for(int j=i;j<12;j+=3)
                variation+=max(0,mult[j]-mult[(j+3)%12]);
            if(variation>3)return false;
            for(int j=i;j<i+6;j+=3)
                if(!mult[j] || !mult[j+6])
                    single[partner(j)]=mult[j]?j+1:j+7;
            if(single[2*i]||single[2*i+1])bad|=bit(i);
        }

        if(count(bad)>=2)for(int i=0;i<3;i++)
            if(single[2*i] && single[2*i+1])return false;
        for(int v=0;v<6;v++){
            int p=v/2;
            int pole=p+3*(1-v%2);
            int repairs=count(bad&~bit(p));
            if(repairs==1) {
                int i=first(bad&~bit(p));
                int a=single[2*i]-1,b=single[2*i+1]-1;
                if(a>=0 && b>=0 && obtuse(pole,a)!=obtuse(pole,b))repairs=2;
            }
            base[v]=repairs;
            int price=repairs>=2 ? two(v) : repairs==1 ? one(v) : 0;
            need[v]=price-offset(v);
            if(need[v]+occ[v]>19)return false;
        }
        return true;
    }
};

// Values modulo 12. A quarter turn is three code steps.
struct Angular {
    int a,b; // closed point if equal, otherwise open interval.
    bool possible(Angular v)const{
        for(int k=-2;k<=2;k++)
            if(v.b+12*k-a>3 && v.a+12*k-b<9)return true;
        return false;
    }
    int side(Angular v)const{
        int strict=(a==b && v.a==v.b);
        for(int k=-2;k<=2;k++) {
            int l=v.a+12*k-b,h=v.b+12*k-a;
            if(l>=strict && h<=6-strict)return 1;
            if(l>=6+strict && h<=12-strict)return -1;
        }
        return 0;
    }
    bool same(Angular v)const{
        if(a==b && v.a==v.b)return a==v.a;
        for(int k=-2;k<=2;k++)
            if(a<v.b+12*k && v.a+12*k<b)return true;
        return false;
    }
};

// Even values are the 12 codes doubled, odd values are open gaps.
// Each mask gives admissible local patterns on the first row.
struct Patterns {
    using WordList=vector<Word>;
    WordList all[41];
    Mask allow[41][41][3][3]{};
    static bool apart(int a,int b){
        int d=abs(a-b);
        return min(d,24-d)+(a&b&1)>6;
    }
    // 2 means indeterminate, 0 means collinear.
    static int det(int a,int b){
        int d=(b-a+24)%24;
        if(!d||d==12)return (a&1)?2:0;
        return d<12?1:-1;
    }
    static bool path(int a,int b,int c,int d,int x,int y){
        int l=det(a,b),r=det(c,d);
        return l&&r&&(l==2||r==2||l==r||apart(x,y));
    }
    static bool valid(const Word& a,int i,const Word& b,int j){
        if(!apart(a[i],b[j]))return false;
        for(int p=0;p<3;++p)if(p!=i){
            int t=3-p-i;
            if(!path(a[p],b[j],a[p],a[t],a[t],b[j]))return false;
            for(int q=0;q<3;++q)if(q!=j)
                if(!path(a[p],b[j],a[i],b[q],a[p],b[q]))return false;
        }
        for(int q=0;q<3;++q)if(q!=j){
            int t=3-q-j;
            if(!path(a[i],b[q],b[t],b[q],a[i],b[t]))return false;
        }
        return true;
    }
    void initialise(){
        for(int k=0;k<41;k++){
            auto a=words[k];if(!a.n)continue;
            for(int b=0;b<24;b++){
                if(a.n>=2 && b!=2*a.w[1])continue;
                int e=(b-2*a.w[0]+24)%24;
                if(a.n==1 && !(e>6&&e<12))continue;
                for(int c=0;c<24;c++){
                    int f=(c-2*a.w[0]+24)%24;
                    if(a.n==3&& c!=2*a.w[2])continue;
                    if(a.n==1 && !(f>12&&f<18))continue;
                    Word p={2*a.w[0],b,c};
                    bool ok=true;
                    for(int i=0;i<3;i++){
                        int u=p[i],v=p[(i+1)%3];
                        if(!apart(u,v)||!det(u,v))ok=false;
                    }
                    if(ok)all[k].push_back(p);
                }
            }
            assert(!all[k].empty()&&all[k].size()<32);
        }
        for(int i=0;i<41;i++)for(int j=0;j<41;j++)
            for(int p=0;p<3;p++)for(int q=0;q<3;q++){
                auto& z=allow[i][j][p][q];
                if(all[i].empty()||all[j].empty()){z=~Mask(0);continue;}
                for(int s=0;s<int(all[i].size());s++)
                    for(auto& w:all[j])if(valid(all[i][s],p,w,q))z|=bit(s);
            }
    }
} directions;

struct Trial {
    static cosine::Test test;
    Shape shape;
    int label[21],anchor[21],limit[21]{};
    Angular angle[21];
    Mask g[28]{},same[28]{},positive[21]{},side[21][2]{};
    Edges possible,remove[maxedges],edge[21][21],at[21],active[6];
    Mask related[7]{};
    int E=0,I[maxedges],J[maxedges];
    Mask cell[maxedges],support[maxedges][2],mid[maxedges];
    struct Blank {int row; Mask allowed[maxedges];};
    vector<Blank> blanks;
    // A row without anchors must have six contacts, two at each
    // slot. Keep 15 partitions by order of first use.
    void impose_blank(int t){
        Blank b{};
        b.row=t;
        int n=0,occ[3]{},part[7]{};
        auto gen=[&](auto&& self,int u,int limit)->void{
            if(u==7){
                for(int e=0;e<E;e++){
                    int i=I[e],j=J[e];
                    if(j/3==t)std::swap(i,j);
                    if(i/3!=t || i%3==part[j/3])b.allowed[e]|=bit(n);
                }
                n++;
                return;
            }
            if(u==t){self(self,u+1,limit);return;}
            for(int i=0;i<=min(2,limit);i++)if(occ[i]<2){
                part[u]=i;++occ[i];self(self,u+1,max(limit,i+1));--occ[i];
            }
        };
        gen(gen,0,0);
        assert(n==15);
        blanks.push_back(b);
    }
    Choices cuts[maxedges],wit[21],legal;
    Edges rows[2187];
    Mask assigned=0;
    Mask init[21]{},inside[21]{},outside[21]{},allowed[21]{};
    // A blocker of a slot is inside when its coordinates on the
    // other two slots are both positive. Otherwise it is outside.
    void sectors(){
        for(int i=0;i<21;i++){
            int t=i/3,y=i%3,x=(y+1)%3,w=(y+2)%3;
            auto& seq=::directions.all[shape.sig[t]];
            if(seq.empty()){
                init[i]=inside[i]=outside[i]=allowed[i]=bit(24)-1;
                continue;
            }
            for(auto& row:seq){
                init[i]|=bit(row[y]);
                for(int b=0;b<24;b++){
                    int d=abs(b-row[y]);d=min(d,24-d);
                    if(d<6)continue;
                    int l=Patterns::det(row[x],b),r=Patterns::det(b,row[w]);
                    if(!l||!r)continue;
                    if(l==r||l==2||r==2)inside[i]|=bit(b);
                    if(l!=r||l==2||r==2)outside[i]|=bit(b);
                }
            }
            allowed[i]=inside[i]|outside[i];
        }
    }
    static Mask okangle[24];
    static void init_mask(){
        for(int i=0;i<24;i++)for(int j=0;j<24;j++){
            int d=abs(i-j);
            if(min(d,24-d)>=6)okangle[i]|=bit(j);
        }
    }
    bool checkrow(int t,const Mask* proj)const{
        int a=3*t,b=a+1,c=a+2;
        if(!proj[a]||!proj[b]||!proj[c])return false;
        if(proj[a]==init[a]&&proj[b]==init[b]&&proj[c]==init[c])return true;
        auto& seq=::directions.all[shape.sig[t]];
        if(seq.empty()){
            for(Mask u=proj[a];u;u&=u-1){
                Mask v=okangle[first(u)];
                for(Mask w=proj[b]&v;w;w&=w-1)
                    if(v&proj[c]&okangle[first(w)])return true;
            }
            return false;
        }
        for(auto& r:seq)
            if((proj[a]&bit(r[0]))&&(proj[b]&bit(r[1]))&&(proj[c]&bit(r[2])))return true;
        return false;
    }
    bool coordinate(int y,int z,bool in){
        int a=3*(y/3)+(y+1)%3,b=3*(y/3)+(y+2)%3;
        if(in)return track.set(a,z,false)&&track.set(b,z,false);
        Parity::Vec v{};
        v.flip(track.idx(a,z));v.flip(track.idx(b,z));v.flip(track.N-1);
        return track.add(v);
    }
    // Each anchor makes a binary pair on choosing its wing mate.
    // ask[side][endpoint] gives possible supporting row contacts.
    struct Gap{
        int v,which[2]; bool inside_side[2];
        Edges ask[2][2];
        Mask provided=0;
        bool missing(int s,const Edges& all)const{
            for(int t=0;t<2;++t)
                if(!(provided & bit(2*s+t)) && (all&ask[s][t]).none())return true;
            return false;
        }
    };
    vector<Gap> gaps;
    void join(int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
    void unlink(int i,int j){g[i]^=bit(j);g[j]^=bit(i);}
    void spans(){
        for(int k=0;k<7;k++){
            const auto& t=words[shape.sig[k]];
            int base=3*k;
            for(int j=0;j<3;j++){
                int a=t.w[j],i=base+j;
                label[i]=a;anchor[i]=-1;limit[i]=6;
                angle[i]={a,a};
                if(a!=ANY){
                    int v=partner(a);
                    anchor[i]=v;
                    join(i,21+v);
                    assigned|=bit(i);
                    limit[i]=7-shape.occ[v];
                }
                join(i,base+(j+1)%3);
            }
            if(t.n==2){
                int a=t.w[0],b=t.w[1];
                if(b-a>6){
                    std::swap(a,b);b+=12;
                }
                assert(b-a>3 && b-a<6);
                angle[base+2]={b+3,a+9};
            }else if(t.n==1){
                int a=t.w[0];
                angle[base+1]={a+3,a+6};
                angle[base+2]={a+6,a+9};
            }else if(t.n==0)for(int j=0;j<3;j++)angle[base+j]={0,24};
        }
        for(int i=21;i<27;i++){
            join(i,U);join(i,21+((i-21)^1));
        }
        for(int i=0;i<21;i++)for(int j=0;j<21;j++)if(i/3!=j/3 &&
                angle[i].same(angle[j]))
            same[i]|=bit(j);
    }

    void directions(){
        for(int a=0;a<21;a++)for(int b=0;b<21;b++){
            if(!angle[a].possible(angle[b]))positive[a]|=bit(b);
            int s=angle[a].side(angle[b]);
            if(s)side[a][s>0]|=bit(b);
        }
    }
    bool directed(int a,int b)const{
        for(int s=0;s<2;s++)
            for(Mask r=g[a]&side[b][!s];r;r&=r-1){
                int i=first(r);
                if(g[b]&positive[i]&side[a][!s])return false;
                if(g[i]&positive[b]&side[a][s])return false;
            }
        return true;
    }
    static constexpr Mask slots(int i){return 7u<<(3*(i/3));}
    // A square can occur only if opposite slots can be aliases.
    // Once two rows are in contact their slots are all distinct.
    bool could_add(int a,int b)const{
        if(g[a]&g[b])return false;
        Mask sa=same[a]&~(slots(b)|related[a/3]),sb=same[b]&~(slots(a)|related[b/3]);
        for(Mask s=g[a]&~sb;s;s&=s-1)
            if(g[first(s)]&g[b]&~sa)return false;
        return directed(a,b)&&directed(b,a);
    }
    void demands(){
        for(Mask s=assigned;s;s&=s-1){
            int x=first(s),v=anchor[x];
            int pole=v/2+3*(1-v%2);
            int q=(pole+12-label[x])%12==3 ? 1:-1;
            Gap d{};d.v=v;
            int y=3*(x/3)+(x+1)%3,w=3*(x/3)+(x+2)%3;
            for(int k=0;k<2;k++){
                bool posrow=words[shape.sig[x/3]].n==1||words[shape.sig[x/3]].w[1]-words[shape.sig[x/3]].w[0]<6;
                int side=q*(posrow?1:-1)*(k==0?-1:1);
                d.inside_side[k]=side>0;d.which[k]=y;
                if(anchor[y]>=0){
                    int z=anchor[y]/2+3*(1-anchor[y]%2);
                    bool pos=obtuse(z,pole)==obtuse(z,label[x]);
                    assert(pos!=d.inside_side[k]);d.provided|=bit(2*pos+k);
                }
                for(int e=0;e<E;e++)if(at[y][e]){
                    int z=I[e]^J[e]^y;
                    int sign=q*angle[x].side(angle[z])*angle[z].side(angle[w])*angle[x].side(angle[w]);
                    bool a=side>0;
                    if((a?sign>=0:sign<=0)&&(init[z]&inside[y]))d.ask[a][k].set(e);
                    if((a?sign<=0:sign>=0)&&(init[z]&outside[y]))d.ask[!a][k].set(e);
                }
                std::swap(y,w);
            }
            gaps.push_back(d);
        }
    }
    bool options(){
        sectors();
        int p=0;
        for(int t=0;t<7;t++)for(int u=0;u<t;u++,p++){
            int start=E;
            for(int i=3*t;i<3*t+3;i++)for(int j=3*u;j<3*u+3;j++){
                if(!angle[i].possible(angle[j]) || !could_add(i,j))continue;
                int a=shape.sig[t],b=shape.sig[u];
                support[E][0]=::directions.allow[a][b][i%3][j%3];
                support[E][1]=::directions.allow[b][a][j%3][i%3];
                if(!support[E][0]||!support[E][1])continue;
                mid[E]=7;
                if(words[a].n==3 && words[b].n==3){
                    assert(group(label[i])!=group(label[j]));
                    mid[E]=bit(3-group(label[i])-group(label[j]));
                }
                for(int v=0;v<6;v++)if(anchor[i]!=v&&anchor[j]!=v)active[v].set(E);
                at[i].set(E);at[j].set(E);
                I[E]=i;J[E]=j;possible.set(E);
                edge[i][j].set(E);edge[j][i].set(E);
                cell[E]=bit(p);cuts[E]=byslot[i]&byslot[j];
                E++;
            }
            for(int i=start;i<E;i++)for(int j=start;j<E;j++)remove[i].set(j);
        }
        for(int i=0;i<21;i++)if(at[i].count()<1+(anchor[i]<0))return false;
        demands();for(int i=0;i<7;i++)if(!words[shape.sig[i]].n)impose_blank(i);
        return true;
    }
    // A choice on seven rows extends to the wings exactly when it
    // does not block both mates of any wing. If it blocks both at
    // just one wing, record anchors it can witness individually.
    bool transversals(int t,Mask chosen,Edges hit,int n=0,int scale=1){
        if(t==7){
            int bad=0;
            Mask unique=0;
            for(int v=0;v<6;v+=2){
                Mask a=g[21+v]&chosen,b=g[22+v]&chosen;
                if(!a||!b)continue;
                if(++bad==2)return true;
                if(count(a)==1)unique|=a;
                if(count(b)==1)unique|=b;
            }
            if(!bad){
                if(hit.none())return false;
                rows[n]=hit;legal.set(n);
            }else for(;unique;unique&=unique-1)wit[first(unique)].set(n);
            return true;
        }
        for(int i=3*t;i<3*t+3;i++){
            Edges add=hit;
            for(Mask s=chosen;s;s&=s-1)add|=edge[i][first(s)];
            if(!transversals(t+1,chosen|bit(i),add,n+(i%3)*scale,3*scale))return false;
        }
        return true;
    }
    struct Backup {int v,threshold;Choices mask;};
    vector<Backup> backups;
    Choices available[6],oncode[12];
    // Conditional witnesses after erasing all anchors at two or
    // three specified codes and choosing a specified pole.
    void prepare_thinning(){
        for(Mask s=assigned;s;s&=s-1)oncode[label[first(s)]]|=byslot[first(s)];
        for(int v=0;v<6;v++){
            int p=v/2,pole=p+3*(1-v%2);
            available[v].set();
            for(int i=0;i<12;i++)
                if(partner(i)==v)available[v]&=~oncode[i];
            auto add=[&](int a,int b,int c=-1){
                int f=2+(c!=-1),which[]={a,b,c},orient[3]{};
                Mask used=0,axes=0;
                for(int i=0;i<f;++i){
                    int x=which[i],s=obtuse(pole,x)?-1:1;
                    if(group(x)==p || (axes&bit(partner(x))) || orient[group(x)]==s)return;
                    axes|=bit(partner(x));orient[group(x)]=s;used|=bit(x);
                }
                Choices q[6],trial=available[v]&~legal;
                int cost=shape.two(v)-shape.offset(v);
                for(int i=0;i<12;++i)
                    if(used&bit(i))cost+=shape.mult[i];
                    else q[partner(i)]|=oncode[i];
                for(int i=0;i<3;i++)if(i!=p)
                    trial&=~(q[2*i]&q[2*i+1]);
                if(f==3)cost=20;
                backups.push_back({v,cost,trial});
            };
            for(int i=0;i<12;i++)if(group(i)!=p)for(int j=0;j<i;j++)if(group(j)!=p){
                add(i,j);
                for(int k=0;k<j;k++)add(i,j,k);
            }
        }
        std::sort(backups.begin(),backups.end(),[](auto& a,auto& b){
            return a.mask.count()<b.mask.count();
        });
    }

    // Upper bounds on residual contacts limit possible missing sides.
    // If no further missing side is affordable, branch on remaining
    // demands and impose the signs of any unique supporters.
    bool pressure(const Edges& free,const Edges& chosen,int placed,
                  int open,const Edges* full,const Choices& live,bool thin,Edges& opts,int& few,Mask* proj){
        int upper[6]{};
        int lows[6]{},doubles[6]{};
        for(auto& d:gaps){
            bool a=d.missing(0,*full),b=d.missing(1,*full);
            lows[d.v]+=a||b;
            doubles[d.v]+=a&&b;
        }
        for(int v=0;v<6;v++){
            int f=count(shape.bad&~bit(v/2))+lows[v];
            if(f>2)return false;
            f=max(f,shape.base[v]);
            if(doubles[v])f=max(2,f);

            int cost=(f>1?shape.two(v):shape.one(v))-shape.offset(v);
            int loss=0;
            for(Mask s=g[21+v]&assigned;s;s&=s-1)
                loss+=max(1,count(g[first(s)])-3);
            upper[v]=min(min(19,placed+open)-loss,int((active[v]&(free|chosen)).count()));
            if(f&&upper[v]<cost)return false;
        }
        for(auto& d:gaps){
            int v=d.v,cap=upper[v]+shape.offset(v)>=shape.two(v)?2:
                upper[v]+shape.offset(v)>=shape.one(v)?1:0;
            if(count(shape.bad&~bit(v/2))+lows[v]<cap)continue;
            bool lost[2]={d.missing(0,*full),d.missing(1,*full)};
            if(cap>=2&&(lost[0]||lost[1]))continue;
            for(int s=0;s<2;s++)if(!lost[s])for(int j=0;j<2;j++)
                if(!(d.provided&bit(2*s+j))){
                    auto p=d.ask[s][j]&*full;
                    int k=p.count();
                    if(!k)return false;
                    if(k==1){
                        int e=p._Find_first(),y=d.which[j],z=I[e]^J[e]^y;
                        bool in=d.inside_side[j]==bool(s);
                        if(!(proj[z]&=in?inside[y]:outside[y]))return false;
                        if(!coordinate(y,z,in))return false;
                    }
                    if((d.ask[s][j]&chosen).none()&&k<few){few=k;opts=p;}
                }
        }
        if(thin)for(auto& b:backups)if(upper[b.v]<b.threshold&&(live&b.mask).none())return false;
        return true;
    }
#include "three_wing_signs.hpp"
    // live avoids the contacts between rows chosen so far.
    // single extends across wings and breaks exactly one of them.
    void visit(Edges free,Edges chosen,const Choices& live,const Choices& single,int placed=0){
        ++stats.nodes;
#ifdef TRACE
        if(stats.nodes%500000==0)
            fprintf(stderr,"p %d %llu %llu %llu %llu %llu %.3f\n",target,(unsigned long long)stats.quoted,(unsigned long long)stats.solve,(unsigned long long)stats.nodes,(unsigned long long)stats.tests,(unsigned long long)stats.left,double(clock())/CLOCKS_PER_SEC);
#endif
        auto missing=live&legal;
        for(Mask s=assigned;s;s&=s-1)if((live&wit[first(s)]).none())return;
        for(auto e=chosen._Find_first();e<maxedges;e=chosen._Find_next(e))
            if((single&cuts[e]).none())return;
        int deg[21],cap[21];
        for(int i=0;i<21;i++){
            cap[i]=limit[i];
            deg[i]=count(g[i])-2;
        }
        for(int i=0;i<21;i++)for(int j=3*(i/3);j<i;j++)
            if((bit(i)|bit(j))&assigned){
                cap[i]=min(cap[i],7-max(2,deg[j]));
                cap[j]=min(cap[j],7-max(2,deg[i]));
            }
        for(auto e=chosen._Find_first();e<maxedges;e=chosen._Find_next(e)){
            int i=I[e],j=J[e];
            cap[i]=min(cap[i],8-max(2,deg[j]));
            cap[j]=min(cap[j],8-max(2,deg[i]));
        }
        for(int i=0;i<21;i++){
            if(deg[i]>cap[i] || cap[i]<2)return;
            if(deg[i]==cap[i])free&=~at[i];
        }
        Mask projection[7];std::fill_n(projection,7,~Mask(0));
        Mask gap=7,proj[21];std::copy_n(init,21,proj);
        for(auto e=chosen._Find_first();e<maxedges;e=chosen._Find_next(e)){
            if(!(projection[I[e]/3]&=support[e][0]))return;
            if(!(projection[J[e]/3]&=support[e][1]))return;
            if(!(gap&=mid[e]))return;
            int i=I[e],j=J[e];
            if(!(proj[i]&=allowed[j])||!(proj[j]&=allowed[i]))return;
        }
        for(auto& b:blanks){
            Mask poss=bit(15)-1;
            for(auto e=chosen._Find_first();e<maxedges;e=chosen._Find_next(e))
                if(!(poss&=b.allowed[e]))return;
            for(auto e=free._Find_first();e<maxedges;e=free._Find_next(e))
                if(!(poss&b.allowed[e]))free.reset(e);
        }
        Mask opened=0;
        for(auto e=free._Find_first();e<maxedges;e=free._Find_next(e)){
            if(!(proj[I[e]]&allowed[J[e]])||!(proj[J[e]]&allowed[I[e]])||!(gap&mid[e])||!(projection[I[e]/3]&support[e][0])||
                    !(projection[J[e]/3]&support[e][1])||
                    (missing&cuts[e]).none()||!could_add(I[e],J[e]))free.reset(e);
            else opened|=cell[e];
        }
        int open=count(opened);
        if(placed>19)return;
        Edges all=chosen|free,opts;
        int need=0,few=maxedges+1;
        for(int i=0;i<21;i++){
            int deficit=2-deg[i];
            if(anchor[i]<0){
                for(int v=0;v<6;v++)if((all&at[i]&active[v]).none())return;
            }
            if(deficit<=0)continue;
            need+=deficit;
            auto p=at[i]&free;
            int k=p.count();
            if(k<deficit)return;
            if(k<few){few=k;opts=p;}
        }
        if(need>2*min(19-placed,open))return;
        if(!pressure(free,chosen,placed,open,&all,live,missing.none()||!(placed%5),opts,few,proj))return;
        for(int t=0;t<7;t++)if(!checkrow(t,proj))return;
        if(missing.none()){
            if(!sign())return;
            ++stats.tests;
            if(test.refuted(28,g,1))return;
            ++stats.left;
            printf("left");
            for(auto x:shape.sig)printf(" %d",x);
            for(auto x:g)printf(" %u",x);
            printf("\n");fflush(stdout);
            return;
        }
        for(auto r=missing._Find_first();r<2187;r=missing._Find_next(r)){
            auto cand=rows[r]&free;
            int k=cand.count();
            if(!k)return;
            if(k<few){few=k;opts=cand;if(k==1)break;}
        }
        for(auto e=opts._Find_first();e<maxedges;e=opts._Find_next(e)){
            free.reset(e);
            int i=I[e],j=J[e];
            related[i/3]|=slots(j);related[j/3]|=slots(i);
            join(i,j);
            int save=track.used;
            if(append(i,j))visit(free&~remove[e],chosen|edge[i][j],live&~cuts[e],
                (single&~cuts[e])|(missing&cuts[e]),placed+1);
            track.restore(save);
            unlink(i,j);
            related[i/3]^=slots(j);related[j/3]^=slots(i);
        }
    }
    void run(){
        spans();directions();
        if(!initial(track)||!options() || !transversals(0,0,Edges{}))return;
        ++stats.solve;
        prepare_thinning();
        visit(possible,Edges{},Choices{}.set(),Choices{});
    }
};
cosine::Test Trial::test;
Mask Trial::okangle[24];

struct Generate {
    Shape s{};
    void visit(int p,int left,int start){
        if(p==7){
            assert(!left);++stats.raw;
            if(!s.admissible()||!s.canonical())return;
            ++stats.quoted;
            if(stats.quoted<begin_key || (end_key && stats.quoted>end_key))return;
#ifdef TRACE
            if((stats.quoted%100)==1)fprintf(stderr,"r %d %llu %llu %llu %llu %llu %.3f\n",target,(unsigned long long)stats.quoted,(unsigned long long)stats.solve,(unsigned long long)stats.nodes,(unsigned long long)stats.tests,(unsigned long long)stats.left,double(clock())/CLOCKS_PER_SEC);
#endif
            Trial trial{};trial.shape=s;trial.run();

            return;
        }
        for(int i=start;i<41;i++){
            int n=words[i].n;
            if((7-p)*n<left)break;
            if(n>left)continue;
            bool ok=true;
            for(int j:words[i].w)if(j!=ANY){
                if(s.occ[partner(j)]>=4 || s.mult[j]>=4)ok=false;
            }
            if(!ok)continue;
            s.sig[p]=i;
            for(int j:words[i].w)if(j!=ANY){
                ++s.occ[partner(j)]; ++s.mult[j];
            }
            visit(p+1,left-n,i+(n==3));
            for(int j:words[i].w)if(j!=ANY){
                --s.occ[partner(j)]; --s.mult[j];
            }
        }
    }
};

int main(int argc,char** argv){
    if(argc>3)begin_key=atoi(argv[3]);
    if(argc>4)end_key=atoi(argv[4]);
    assert(argc<=5);
    make_words();directions.initialise();Trial::init_mask();
    for(target=argc>1?atoi(argv[1]):15;target<=(argc>2?atoi(argv[2]):18);++target){
        stats=Stats{};
        Generate{}.visit(0,target,0);
        printf("%d ",target);
        stats.print();
        assert(stats.left==0);

    }
}
