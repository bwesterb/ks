// The six donors at an isolated threefold label. See 056bp10.
// Active vertices 0..5 are the partners through x, followed by
// tagged and then untagged donor rays. Vertex N is x, the next
// nb vertices are the other horizontal labels, the last the pole.
// All shifts by bit positions are unsigned and assertions stay on.
#include <algorithm>
#include <array>
#include <set>
#include "../squared_intervals.hpp"
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using Mask=unsigned;
using Row=array<int,3>;
using Graph=array<Mask,26>;
using Edges=__uint128_t;
inline Mask b(int i){return Mask(1)<<i;}
inline Edges em(int i){return Edges(1)<<i;}
int low(Edges x){return ((uint64_t)x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int sizee(Edges x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int pop(Mask q){return __builtin_popcount(q);}
int fst(Mask q){return __builtin_ctz(q);}
template<class Fn>void each(Mask q,Fn f){for(;q;q&=q-1)f(fst(q));}
void join(Graph&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
void away(Graph&g,int i,int j){g[i]^=b(j);g[j]^=b(i);}
bool admit(const Graph& g,int i,int j){
    if((g[i]&(g[j]|b(j))))return false;
    for(Mask q=g[i];q;q&=q-1)if(g[fst(q)]&g[j])return false;
    return true;
}
int N,nb,total,start,q;
constexpr int first=6,turn=8;
int depths[6]{};

long long bare,tagged,legal,trials,branch,tests;
// Double the direction indices, using odd numbers for open gaps.
using Pos=uint64_t;
inline Pos pb(int i){return Pos(1)<<i;}
inline int fstp(Pos t){return __builtin_ctzll(t);}
Pos active;
Pos farpos[40];
void init(){
    active=pb(4*turn)-2-pb(2*turn);
    for(int i=0;i<4*turn;i++)for(int j=0;j<4*turn;j++){
        int d=abs(i-j);
        if(min(d,4*turn-d)+(i&j&1)>turn)farpos[i]|=pb(j);
        else farpos[i]&=~pb(j);
    }
}
struct Domains {
    Pos d[6]{active,active,active,active,active,active};
    Mask both[6]{};
    bool possible()const{
        for(int i=0;i<N-start;i++){
            if(!d[i])return false;
            for(Mask q=both[i];q;q&=q-1){
                int j=fst(q);
                bool ok=false;
                for(Pos t=d[i];t&&!ok;t&=t-1)ok=d[j]&farpos[fstp(t)];
                if(!ok)return false;
            }
        }
        return true;
    }
    bool insert(int i,int j,const int* pos){
        assert(i>j);
        if(j>=start)both[i-start]|=b(j-start);
        else if(i>=start)d[i-start]&=farpos[pos[j]];
        else return farpos[pos[i]]&pb(pos[j]);
        return possible();
    }
};
// A colour refinement suffices to recognise many isomorphic graphs.
// The complete adjacency masks in the resulting order are compared.
set<Graph> store;
long long distinct;
bool fresh(const Graph& g){
    int id[26]{},color[26]{},h[26]{};
    array<array<int,26>,26> count;
    for(int i=0;i<total;i++)id[i]=i;
    int groups=1;
    while(groups<total){
        for(int i=0;i<total;i++){
            count[i].fill(0);
            each(g[i],[&](int j){++count[i][color[j]];});
        }
        auto less=[&](int i,int j){
            if(color[i]!=color[j])return color[i]<color[j];
            if(count[i]!=count[j])return count[i]<count[j];
            return i<j;
        };
        sort(id,id+total,less);
        int q=1;h[id[0]]=0;
        for(int i=1;i<total;i++){
            int u=id[i-1],v=id[i];
            q+=color[u]!=color[v]||count[u]!=count[v];
            h[v]=q-1;
        }
        if(q==groups)break;
        copy(h,h+total,color);
        groups=q;
    }
    Graph k{};
    for(int i=0;i<total;i++)for(int j=0;j<total;j++)if(g[id[i]]&b(id[j]))k[i]|=b(j);
    return store.insert(k).second;
}
Graph reorder(const Graph& g){
    int id[26],score[26]{};
    for(int i=0;i<total;i++){
        id[i]=i;
        each(g[i],[&](int j){score[i]+=pop(g[j]);});
    }
    sort(id,id+total,[&](int i,int j){return score[i]!=score[j]?score[i]<score[j]:i<j;});
    Graph m{};
    for(int i=0;i<total;i++)for(int j=0;j<total;j++)if(g[id[i]]&b(id[j]))m[i]|=b(j);
    return m;
}
struct Check{
    Graph g{};
    int mandatory=0,demand=0,basecontacts=0;
    int pos[26]{},tag[26]{};
    Mask group[6]{},inc[26]{},required=0;
    Domains possible;
    Edges opt[26][26]{},all=0;
    int a[120]{},d[120]{},m=0;
    vector<Edges> clauses,witness[22],private_edge[16];
    // Choose active slots meeting the six outside bases. At the end
    // all three pairs at x must still have a choice. Also collect the
    // trials that could witness necessity of one retained tag.
    bool select(int r,Mask chosen=0,Mask hit=0,Edges forbid=0){
        Mask clash=hit&(hit>>1)&21;
        if(r==6){
            if(!clash){
                if(!forbid)return false;
                clauses.push_back(forbid);
            }else if(pop(clash)==1){
                int f=fst(clash);
                for(int p:{f,f+1}){
                    Mask hits=g[p]&chosen;
                    if(pop(hits)==1)witness[fst(hits)].push_back(forbid);
                }
            }
            return true;
        }
        if(chosen&group[r])return select(r+1,chosen,hit,forbid);
        for(Mask t=group[r];t;t&=t-1){
            int i=fst(t);
            if(chosen&g[i])continue;
            Mask now=hit|(g[i]&63);
            if(pop(now&(now>>1)&21)>1)continue;
            Edges add=forbid;
            each(chosen,[&](int j){add|=opt[i][j];});
            if(!select(r+1,chosen|b(i),now,add))return false;
        }
        return true;
    }
    Pos places(int i)const{return i<start?pb(pos[i]):possible.d[i-start];}
    // Sign of det(w,j,x) after orienting j towards v.
    int side(int w,int j)const{
        int mask=0;
        for(Pos a=places(w);a;a&=a-1)for(Pos b=places(j);b;b&=b-1){
            int p=fstp(a),q=fstp(b),d=(q-p+4*turn)%(4*turn);
            if(!d||d==2*turn){if(p&1)return 3;continue;}
            mask|=(d<2*turn)==(q<2*turn)?1:2;
        }
        return mask;
    }
    // Count repairs at the remaining binary pairs. The two endpoints
    // of a pair use opposite sign conventions, so flip the second.
    bool support(int depth)const{
        int m=pop(required)+depth+basecontacts;
        if(m<demand)return false;
        int other=0;
        for(int p=0;p<nb;p++){
            int both=3;
            for(Mask s=group[p];s;s&=s-1){
                int i=fst(s),w=fst(group[p]^b(i)),signs=0;
                for(Mask t=g[i]&~group[p]&(b(N)-1);t;t&=t-1){
                    int j=fst(t);
                    bool disjoint=j<6;
                    for(Mask q=inc[j];q;q&=q-1)disjoint|=!(group[fst(q)]&group[p]);
                    if(disjoint)signs|=side(w,j);
                }
                if(i>w)signs=((signs&1)<<1)|(signs>>1);
                both&=signs;
            }
            other+=2-pop(both);
        }
        return !other||(!mandatory&&other==1&&m>=(nb==2?24:21));
    }
    void test(int depth){
        if(!support(depth))return;
        ++tests;
        if(!fresh(g))return;
        ++distinct;
        static cosine::Test tst;
        Graph m=reorder(g);int k=0;
        for(int d:{1,4,12,34,64})if(tst.refuted(total,m.data(),d))break;else ++k;
        ++depths[k];
        if(k==5){
            fprintf(stderr,"left %d",total);
            for(int i=0;i<total;i++)fprintf(stderr," %u",g[i]);
            fprintf(stderr,"\n");
        }
    }
    static bool alive(const vector<Edges>& h,Edges used){
        for(auto c:h)if(!(c&used))return true;
        return false;
    }
    // Preserve all witnesses. Branch on a shortest uncut assignment.
    void visit(Edges free,Edges used,int depth=0){
        for(Mask t=required;t;t&=t-1)if(!alive(witness[fst(t)],used))return;
        for(int r=0;r<depth;r++)if(!alive(private_edge[r],used))return;
        ++branch;Edges ask=0;int few=111;
        for(auto c:clauses)if(!(c&used)){
            Edges t=free&c;int k=sizee(t);
            if(!k)return;
            if(k<few){few=k;ask=t;}
        }
        if(!ask){test(depth);return;}
        for(;ask;ask&=ask-1){
            int e=low(ask),i=a[e],j=d[e];
            free&=~em(e);
            if(!admit(g,i,j))continue;
            Domains now=possible;
            if(!now.insert(i,j,pos))continue;
            assert(depth<16);
            private_edge[depth].clear();
            for(auto c:clauses)if((c&em(e))&&!(c&used))private_edge[depth].push_back(c^em(e));
            join(g,i,j);swap(now,possible);
            visit(free,used|em(e),depth+1);
            away(g,i,j);swap(now,possible);
        }
    }
    void run(){
        for(int i=0;i<6;i++)join(g,i,i^1);
        for(int i=0;i<6;i++)join(g,i,N);
        for(int i=first;i<N;i++)if(tag[i]>=0){
            join(g,i,tag[i]);
            pos[tag[i]]=(pos[i]+turn)%(4*turn);
            required|=b(i);
        }

        for(int i=N;i<=N+nb;i++)join(g,i,total-1);

        for(int t=0;t<6;t++){
            if(pop(group[t])!=3)return;
            each(group[t],[&](int i){
                inc[i]|=b(t);g[i]|=group[t]^b(i);
            });
        }
        for(int i=0;i<total;i++)for(int j=0;j<i;j++){
            Mask q=g[i]&g[j];
            if(pop(q)>1)return;
            if(q&&(g[i]&b(j))&&!(inc[i]&inc[j]&inc[fst(q)])){
                if(i==N&&j<6)continue;
                if(i<6&&j==(i^1))continue;
                return;
            }
        }
        ++legal;
        for(int i=0;i<6;i++)group[i]&=b(N)-1;
        for(int i=first;i<N;i++)for(int j=first;j<i;j++){
            if(inc[i]&inc[j]){
                bool cross=false;
                for(Mask u=inc[i];u;u&=u-1)for(Mask w=inc[j];w;w&=w-1)
                    cross|=!(group[fst(u)]&group[fst(w)]);
                basecontacts+=cross;
            }
            Domains now=possible;
            if(now.insert(i,j,pos)&&admit(g,i,j)){
                opt[i][j]=opt[j][i]=em(m);a[m]=i;d[m]=j;all|=em(m++);
            }
        }
        if(!select(0))return;
        ++trials;visit(all,0);
    }
};
// A tag is coded by one of the directions 1,2,3 in each quadrant.
// The other markers are 16 for an untagged active slot, 17 for
// the horizontal label perpendicular to x, and 0,8 for labels
// whose projection onto x-perp points along the reference line.
struct Patterns {
    vector<Row> binary,full;
    Row rows[6];
    int seq[16]{},id[16]{},occ[16]{},marked[16]{},length=0;
    int hits[16]{};
    int work=0;
    int blanks(Row r){return (r[0]==16)+(r[1]==16)+(r[2]==16);}
    bool admit(Row row)const{
        for(int i=1;i<3;i++)for(int j=0;j<i;j++)if(row[i]<16&&row[j]<16){
            int d=abs(row[i]-row[j]);
            d=min(d,16-d);if(d<=4||d>=8)return false;
        }
        return true;
    }
    void run(){
        for(int i=1;i<=16;i++)if(i%4||i==16)
        for(int j=i;j<=16;j++)if(j%4||j==16){
            for(int z:{0,8})if(admit({i,j,z}))binary.push_back({i,j,z});
            if(i==16)binary.push_back({i,j,17});
            for(int k=j;k<=16;k++)if((k%4||k==16)&&admit({i,j,k}))full.push_back({i,j,k});
        }
        build(0,0,0,0,0);
    }
    bool canonical()const{
        for(int rev:{0,1})for(int shift:{0,8})if(rev||shift){
            Row alt[6];
            for(int t=0;t<6;t++){
                alt[t]=rows[t];
                for(int& v:alt[t])if(v<16)v=(16+shift+(rev?-v:v))%16;
                if(t<nb){if(alt[t][1]<alt[t][0])swap(alt[t][0],alt[t][1]);}
                else sort(alt[t].begin(),alt[t].end());
            }
            for(int i=1;i<6;i++)for(int j=i;j>(i<nb?0:nb)&&alt[j]<alt[j-1];j--)swap(alt[j],alt[j-1]);
            if(lexicographical_compare(alt,alt+6,rows,rows+6))return false;
        }
        return true;
    }
    // Give each occurrence the next new name or any existing name
    // of the same code, with exactly q repeated occurrences.
    void aliases(int n,int reps){
        if(reps>q||reps+length-n<q)return;
        if(n==length){if(reps==q)emit();return;}
        int j=n-reps,code=seq[n];
        id[n]=j;marked[j]=code;occ[j]=b(hits[n]);
        aliases(n+1,reps);
        if(reps==q)return;
        for(int i=0;i<j;i++)if(marked[i]==code&&!(occ[i]&b(hits[n]))){
            id[n]=i;occ[i]|=b(hits[n]);
            aliases(n+1,reps+1);
            occ[i]^=b(hits[n]);
        }
    }
    void emit(){
        ++tagged;
        Check c{};
        int next=6,remap[16]{},t=N-6;
        for(int i=0;i<t;i++)if(marked[i]<16){
            int p=marked[i];
            remap[i]=next;
            c.tag[next]=2*(p%4-1)+(p/4)%2;c.pos[next]=2*p;
            ++next;
        }
        start=next;
        if(start+15-q-6<work)return;
        for(int i=0;i<t;i++)if(marked[i]==16){
            remap[i]=next;c.tag[next++]=-1;
        }
        assert(N-start<=6&&next==N);
        int x=0;
        for(int r=0;r<6;r++){
            int stop=r<nb?2:3;
            for(int j=0;j<stop;j++)c.group[r]|=b(remap[id[x+j]]);
            if(r<nb)c.group[r]|=b(N+1+r);
            for(int j=0;j<stop;j++)if(rows[r][j]==16){
                int w=remap[id[x+j]]-start;
                if(rows[r][2]==17)c.possible.d[w]&=pb(8)|pb(24);
                for(int p=0;p<3;p++){
                    int code=rows[r][p];
                    if(code<16)c.possible.d[w]&=farpos[2*code];
                    else if(code==16&&p<j)c.possible.both[w]|=b(remap[id[x+p]]-start);
                }
            }
            x+=stop;
        }
        if(!c.possible.possible())return;
        c.demand=work;
        c.mandatory=work>0;
        c.run();
    }
    // At a complete list f counts available repairs on the three
    // pairs through x. In the prefix test f counts sides already
    // supplied. One more slot can supply at most one more side.
    void build(int r,int low,Mask used,int tag,int special){
        if(r==6){
            int f=0;
            for(int i=1;i<=3;i++){
                Mask mask=used>>i;
                if(!(mask&257)||!(mask&(257<<4)))return;
                f+=((mask&17)!=17)+(((mask>>8)&17)!=17);
            }
            if(f>=2&&tag+15-q<(nb==2?29:27))return;
            if(!canonical())return;
            work=f>=2?(nb==2?29:27):f?(nb==2?19:16):0;
            ++bare;

            length=0;
            for(int t=0;t<6;t++)for(int i=0;i<(t<nb?2:3);i++){
                seq[length]=rows[t][i];hits[length++]=t;
            }
            aliases(0,0);return;
        }
        auto& choices=r<nb?binary:full;
        int slots=3*(5-r)-max(0,nb-r-1);
        for(int i=low;i<(int)choices.size();i++){
            Row row=choices[i];Mask mask=used;
            int extra=(r<nb&&row[2]==17);
            if(special+extra>1)continue;
            for(int j=0;j<(r<nb?2:3);j++)if(row[j]<16)mask|=b(row[j]);
            int t=tag+(r<nb?2:3)-blanks(row);
            if(pop(mask)+slots<8)continue;
            int f=pop(mask&(mask>>4)&0x0e0e);
            if(max(0,5-f)>slots&&t+slots+15-q<(nb==2?29:27))continue;
            rows[r]=row;
            build(r+1,r+1==nb?0:i+(blanks(row)==0),mask,t,special+extra);
        }
    }
};
// The threefold table of 056by10. The extra step from 26 to 27
// for two repairs at k=6 is the independent inequality of 056by.
void costs(){
    constexpr long long P=100000000014LL,L=89269162477LL,C=414222605LL;
    constexpr long long G[]={0,11965201762LL,21497477080LL,29239758200LL};
    for(int k:{5,6}){
        auto need=[&](int a,int b,int c){
            long long rem=2*(P-(9-k)*(P-L))-G[3-a]-G[3-b]-(2*(k-3)-c)*G[1];
            return (rem+2*C-1)/(2*C);
        };
        assert(need(1,0,0)==(k==5?19:16));
        assert(need(0,0,1)==(k==5?24:21));
        assert(min(need(2,0,0),need(1,1,0))==(k==5?29:26));
        assert(need(1,0,1)>36-k);
        assert(need(0,0,2)>36-k);
    }
}
int main(int argc,char**argv){
    init();costs();
    for(nb=2;nb<=3;nb++)for(q=0;q<=8-nb;q++){
        if(argc>1&&10*nb+q<atoi(argv[1]))continue;
        if(argc>2&&10*nb+q>atoi(argv[2]))continue;
        N=24-nb-q;total=N+nb+2;
        bare=legal=trials=branch=tests=tagged=distinct=0;
        fill(depths,depths+6,0);store.clear();
        Patterns a{};a.run();
        printf("N %d k %d bare %lld tagged %lld legal %lld trials %lld branch %lld "
               "tests %lld distinct %lld",N,nb+3,bare,tagged,legal,trials,branch,tests,distinct);
        for(int i:depths)printf(" %d",i);
        printf("\n");fflush(stdout);
        if(depths[5])return 1;
    }
}
