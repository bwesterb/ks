// Five donors at a threefold horizontal label, see 056bp9.
// Active vertices 0..5 are the partners through x.
// h = 6 means H contains another active neighbour y of x, called 6.
// Otherwise h is the partner repeated in H. H's mates are first
// and first+1. The ten chosen blockers use named vertices below
// start, including any repeated H mates used in that capacity.
// Vertices start..N-1 are spares. N is x, N+1..N+nb the other
// horizontal labels, and N+1+nb the pole.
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
int N,nb,total,start,first,turn;
long long bare,tagged,legal,trials,branch,tests,left;
long long deeper;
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
    Pos d[3]{active,active,active};
    Mask both[3]{};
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
struct Check{
    int h; Graph g{};
    int pos[26]{},tag[26]{};
    Mask group[6]{},inc[26]{},required=0;
    Domains possible;
    Edges opt[26][26]{},all=0;
    int a[110]{},d[110]{},m=0;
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
        // A witness using the H slot h selects h in H. If h is
        // repeated, selecting it also supplies its own x pair.
        Mask allowed=h==6?0:b(h&~1);
        if(r==5&&!(clash&~allowed)){
            Mask hits=g[h]&chosen;
            if(pop(hits)==1)witness[fst(hits)].push_back(forbid);
        }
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
    // Every binary pair with a leaf of directed degree < 2
    // needs a repair. Count such pairs (at most one).
    bool support()const{
        int defects=0;
        for(int p=0;p<3;p++){
            bool good=true;
            for(int i:{2*p,2*p+1}){
                int count=0;
                for(Mask q=g[i]&(b(N)-b(first));q;q&=q-1)count+=bool(inc[fst(q)]&31);
                if(count<2)good=false;
            }
            defects+=!good;
        }
        for(int p=0;p<nb;p++){
            bool good=true;
            for(Mask s=group[p];s;s&=s-1){
                int i=fst(s),count=0;
                for(Mask t=g[i]&~group[p]&(b(N)-1);t;t&=t-1){
                    int j=fst(t);
                    bool disjoint=j<6;
                    for(Mask q=inc[j];q;q&=q-1)disjoint|=!(group[fst(q)]&group[p]);
                    count+=disjoint;
                }
                if(count<2)good=false;
            }
            defects+=!good;
        }
        return defects<=1;
    }
    void test(){
        if(!support())return;
        ++tests;
        if(!fresh(g))return;
        ++distinct;
        static cosine::Test tst;
        if(tst.refuted(total,g.data(),1))return;
        ++deeper;
        if(tst.refuted(total,g.data(),8))return;
        ++left;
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
        if(!ask){test();return;}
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
        ++tagged;
        for(int i=0;i<6;i++)join(g,i,i^1);
        for(int i=0;i<6;i++)join(g,i,N);
        for(int i=first;i<N;i++)if(tag[i]>=0){
            join(g,i,tag[i]);
            if(i>=first+2)required|=b(i);
        }

        if(h==6)join(g,N,h);
        for(int i=N;i<=N+nb;i++)join(g,i,total-1);
        group[5]=b(h)|b(first)|b(first+1);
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
        for(int i=0;i<5;i++)group[i]&=b(N)-1;
        for(int i=first;i<N;i++)for(int j=first;j<i;j++){
            Domains now=possible;
            if(now.insert(i,j,pos)&&admit(g,i,j)){
                opt[i][j]=opt[j][i]=em(m);a[m]=i;d[m]=j;all|=em(m++);
            }
        }
        if(!select(0))return;
        ++trials;visit(all,0);
    }
};
struct Generator {
    int poor,h,shared,y,dy;
    int pos[25]{},tag[25]{};
    vector<Row> binary,full;
    array<Row,5> rows;
    Pos domain[7]{};
    Mask need;
    // Spare rays may carry one additional tag.
    void mark(Check& c,int i,Domains where){
        if(!where.possible())return;
        if(i==N){Check a=c;a.possible=where;a.run();return;}
        assert(start<=i&&i<start+3);
        c.tag[i]=-1;mark(c,i+1,where);
        for(int t=0;t<first;t++)if(where.d[i-start]&domain[t]){
            c.tag[i]=t;Domains next=where;next.d[i-start]&=domain[t];
            mark(c,i+1,next);
        }
    }
    bool spare(int i)const{return i>=start&&i<N;}
    bool known(int i)const{return (i<start||i>=22);}
    // Generate triples, actual vertex numbers except for the labels
    // 22, 23, 24 at 0, 180 and perpendicular to x, respectively.
    void add(Row row,bool pair){
        for(int i=1;i<3;i++)for(int j=0;j<i;j++)if(known(row[i])&&known(row[j])){
            int d=abs(pos[row[i]]-pos[row[j]]);
            d=min(d,4*turn-d);if(d<=turn||d>=2*turn)return;
        }
        (pair?binary:full).push_back(row);
    }
    // The donor rows are sorted within the binary and full groups.
    // In a lexicographically least naming the spare names used in
    // every prefix form an initial segment.
    void build(int r,int lower,Mask mask,Domains where){
        if(r==5){
            if((mask&need)!=need)return;
            ++bare;
            Check c{};c.h=h;
            for(int i=first;i<start;i++)c.pos[i]=pos[i],c.tag[i]=tag[i];
            for(int t=0;t<5;t++)for(int i:rows[t])c.group[t]|=b(i>=22?N+1+t:i);
            mark(c,start,where);return;
        }
        assert(0<=r&&r<5);
        const auto& base=r<nb?binary:full;
        int slots=3*(4-r)-max(0,nb-r-1);
        for(int n=lower;n<(int)base.size();n++){
            const Row& row=base[n];
            Mask t=mask|b(row[0])|b(row[1])|b(row[2]);
            if(pop(need&~t)>slots)continue;
            Mask used=(t&(b(N)-1))>>start;
            if(used&(used+1))continue;
            bool dup=false;
            for(int s=0;s<r;s++)if(pop((b(row[0])|b(row[1])|b(row[2]))&
                (b(rows[s][0])|b(rows[s][1])|b(rows[s][2]))&(b(N)-1))>=2)dup=true;
            if(dup)continue;
            Domains now=where;
            if(row[2]==24){
                for(int w:{row[0],row[1]})now.d[w-start]&=pb(turn)|pb(3*turn);
            }
            for(int i:row)if(spare(i)){
                for(int j:row)if(known(j)&&j!=24)now.d[i-start]&=farpos[pos[j]];
                else if(spare(j)&&j<i)now.both[i-start]|=b(j-start);
            }
            if(!now.possible())continue;
            rows[r]=row;
            build(r+1,r+1==nb?0:n+1,t,now);
        }
    }
    void run(){
        int m=first+2;
        need=b(N)-b(first+2);
        // H with an extra neighbour. Try four ranks and any quadrant
        // for its donor blocker, aligning the first mate with it.
        if(h==6){
            tag[m]=6;pos[m]=pos[first]=2*y+dy*turn;
            pos[first+1]=(pos[first]+2*turn)%(4*turn);
            ++m;
        }
        // H with a repeated partner. The shared bits specify which
        // of H's mates are among the ten chosen donor blockers.
        int rank=1;
        for(int i=0;i<3;i++){
            if(rank==y)++rank;
            if(h==2*i||h==2*i+1){
                pos[first]=2*rank+(h%2)*turn;
                pos[first+1]=pos[first]+2*turn;
            }
            for(int j=0;j<(i==poor?2:4);j++){
                int t=2*i+(j%2),u=2*rank+turn*j;
                int w=t==h&&(shared&b(j/2))?first+j/2:m++;
                need|=b(w);
                tag[w]=t;pos[w]=u;
            }
            ++rank;
        }
        if(m!=start)return;
        tag[first]=tag[first+1]=h;
        for(int i=first;i<start;i++)domain[tag[i]]|=pb(pos[i])|pb((pos[i]+2*turn)%(4*turn));
        pos[22]=0;pos[23]=2*turn;
        for(int i=first;i<N;i++)for(int j=i+1;j<N;j++){
            add(Row{i,j,22},true);add(Row{i,j,23},true);
            if(spare(i))binary.push_back({i,j,24});
            for(int k=j+1;k<N;k++)add(Row{i,j,k},false);
        }
        sort(full.begin(),full.end());sort(binary.begin(),binary.end());
        build(0,0,0,Domains{});
    }
};
int main(){
    for(first=7;first>=6;first--){
        turn=first==7?10:8;
        init();
        for(nb=2;nb<=3;nb++)for(N=first==7?20:16;N<=17+first-nb;N++){
            total=N+nb+2;
            store.clear();
            bare=legal=trials=branch=tests=left=tagged=distinct=deeper=0;
            if(first==7){
                start=20;
                for(int p=0;p<3;p++)for(int y=1;y<=4;y++)for(int d=0;d<4;d++){
                    Generator r{};r.h=6;r.poor=p;r.y=y;r.dy=d;
                    r.run();
                }
            }else{
                for(int s=0;s<4;s++){
                    start=18-pop(s);
                    if(start>N||N-start>5-nb)continue;
                    for(int p=0;p<3;p++)for(int h=0;h<6;h++){
                        Generator r{};r.h=h;r.poor=p;r.shared=s;
                        r.run();
                    }
                }
            }
            printf("extra %d N %d k %d bare %lld tagged %lld legal %lld trials %lld branch %lld "
                   "tests %lld distinct %lld deeper %lld left %lld\n",
                   first==7,N,nb+3,bare,tagged,legal,trials,branch,tests,distinct,deeper,left);
            fflush(stdout);
            if(left)return 1;
        }
    }
}
