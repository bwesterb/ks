// Seven cyclic bases and five loose.
#ifdef NDEBUG
#error Enable assertions
#endif
// Reuse the canonical enumeration of 056w with one isolated dummy base.
#include "../base-types/pentagon_loose.hpp"
#include "../squared_intervals.hpp"
#include <iostream>
#include <limits>
#include <tuple>
#include <map>

using namespace std;
using Capacity=array<int,14>;
constexpr int offset=15;
constexpr Mask targets=bit(offset)-1;
struct Profile {
    Capacity cap;
    Mask choice[29];
    int total[29],count=0;
};
map<int,array<array<vector<Profile>,11>,2>> profiles;
map<int,vector<Mask>> selections;
constexpr pair<int,int> internal_pairs[14]={
 {0,10},{1,11},{2,12},{3,13},{4,7},{5,8},{6,9},
 {7,10},{7,11},{8,11},{8,12},{9,12},{9,13},{10,13}};

void init_core(Graph& g,int code) {
    for(int i=offset;i<29;++i)g.g[i]=0;
    for(int i=0;i<7;i++)g.triple(offset+i,offset+(i+1)%7,offset+7+i);
    for(int i=0;i<14;++i)if(code&bit(i)){
        auto[a,b]=internal_pairs[i];
        assert(!g.square(offset+a,offset+b));
        g.add(offset+a,offset+b);
    }
    if(!selections.count(code)) {
        auto &v=selections[code];
        for(Mask s=0;s<bit(14);s++){
            bool ok=true;
            for(int i=0;i<7;i++)
                if(count_bits(s&(bit(i)|bit((i+1)%7)|bit(7+i)))!=1) ok=false;
            for(Mask a=s;a;a&=a-1)
                if(g.g[offset+first(a)]&(s<<offset))ok=false;
            if(ok)v.push_back(s);
        }
        assert(v.size()<=29&&!v.empty());
    }
}

// At each subset of loose slots record whether all of them can be omitted.
struct Blocking {
    Mask free_slots=0,twice=0,seen=0;
    int spare;
    array<unsigned char,bit(offset)> can{};
    vector<Mask> hits[offset+1];
    void mark(const Graph& g,int i=0,Mask used=0) {
        if(i==offset){can[targets^used]=1;return;}
        for(int x=i;x<i+3;x++)if(!(g.g[x]&used))mark(g,i+3,used|bit(x));
    }

    Blocking(const Graph& g,int h):spare(h) {
        for(int x=0;x<offset;x++){
            int d=count_bits(g.g[x])-2;
            if(d)seen|=bit(x);
            if(d<2)free_slots|=bit(x);
            if(d==2)twice|=bit(x);
        }
        mark(g);
        for(Mask a=1;a<=targets;a*=2)
            for(Mask i=0;i<targets;i+=a+a)
                for(Mask j=i;j<i+a;j++)can[j]|=can[j+a];
        for(Mask s=0;s<=targets;s++){
            if(can[s]||(s&~(free_slots|twice))||count_bits(s&twice)>h)continue;
            bool minimal=true;
            for(Mask p=s;p;p&=p-1)if(!can[s^bit(first(p))]){minimal=false;break;}
            if(minimal)hits[count_bits(s)].push_back(s);
        }
    }
};

struct State {
    Mask allow[14]{}; // candidate neighbours of each core ray
    Mask seen,twice;
    int spare;
};

cosine::Test tester;
long long graphs,attempts,nodes,intervals,retries;
bool full(Mask h) { return (h>>first(h))==7 && first(h)%3==0; }

struct Search {
    Graph& g;
    const Blocking& cuts;

    const Profile* profile=nullptr;
    Capacity cap;
    Mask used[14]{};
    Mask deny[14][15][14];
    Search(Graph& g,const Blocking& cuts) : g(g),cuts(cuts) {
        // After adding x-y, a crossing i-j is forbidden if it would make
        // a square with these two crossings and two non-crossing edges.
        for(int x=0;x<14;x++) {
            Mask neighbours=g.g[x+offset]>>offset;
            Mask close=bit(x);
            for(Mask u=neighbours;u;u&=u-1) close|=g.g[offset+first(u)]>>offset;
            for(int y=0;y<15;y++) {
                Mask near=bit(y);
                for(Mask u=g.g[y];u;u&=u-1) near|=g.g[first(u)];
                for(int i=0;i<14;i++)
                    deny[x][y][i]=(x==i ? near : 0)
                        | ((neighbours&bit(i)) ? g.g[y] : 0)
                        | ((close&bit(i)) ? bit(y) : 0);
            }
        }
    }

    bool possible(const State& st) const {
        Mask covered=st.seen;
        for(int x=0;x<14;x++) {
            if(count_bits(st.allow[x])<cap[x]) return false;
            covered|=st.allow[x];
        }
        return covered==targets;
    }

    State add(const State& st,int x,int y) {
        State child=st;
        int d=count_bits(g.g[y])-2;
        assert(d<=1+st.spare);
        cap[x]--;
        used[x]|=bit(y);
        g.add(x+offset,y);
        Mask block=0;
        child.seen|=bit(y);
        if(d==1) {
            child.twice|=bit(y);
            if(!st.spare) block=bit(y);
        }
        if(d==2) {
            child.spare--;
            block=st.twice;
        }
        for(int i=0;i<14;i++) child.allow[i]&=~(deny[x][y][i]|block);
        if(!cap[x]) child.allow[x]=0;
        return child;
    }

    void drop(int x,int y) {
        g.drop(x+offset,y);
        used[x]^=bit(y);
        cap[x]++;
    }

    // Even this partial set of perpendicularities must be realisable.
    void finish() {
        ++intervals;
        if(tester.refuted(29,g.g,2))return;
        ++retries;
        if(tester.refuted(29,g.g,8))return;
        for(int x=0;x<29;x++)cerr<<g.g[x]<<" ";
        cerr<<endl;
        assert(false && "Unresolved graph");
    }

    // The chosen core selection S must hit the loose slots in missing.
    void assign(Mask S,Mask missing,Mask rem,const State& st) {
        if(!missing) { search(rem,st); return; }
        int y=first(missing);
        for(Mask t=S;t;t&=t-1) {
            int x=first(t);
            if(!(st.allow[x]&bit(y)) || g.square(x+offset,y)) continue;
            assign(S,missing&(missing-1),rem,add(st,x,y));
            drop(x,y);
        }
    }

    // Filter the minimal cuts. The score serves only to pick a branching order.
    void search(Mask rem,const State& st) {
        ++nodes;
        if(!possible(st)) return;
        const Profile& p=*profile;
        int winner=-1,left=0;
        uint64_t score=numeric_limits<uint64_t>::max();
        Mask chosen=0,can=0;
        for(Mask z=rem;z;z&=z-1) {
            int i=first(z);
            Mask occupied=0,eligible=0,S=p.choice[i];
            int qty=0,active=0;
            for(Mask a=S;a;a&=a-1) {
                int x=first(a);
                occupied|=used[x];
                eligible|=st.allow[x];
                qty+=cap[x];
                active+=cap[x]>0;
            }
            uint64_t sum=0;
            bool done=false;
            for(int k=3;k<=p.total[i];k++) {
                for(Mask h:cuts.hits[k]) {
                    if(h&~(occupied|eligible)) continue;
                    Mask need=h&~occupied;
                    if(!need) { done=true; break; }
                    int r=count_bits(need);
                    if(r>qty || (k==3 && r>active && full(h))) continue;
                    uint64_t cost=1;
                    for(Mask t=need;t;t&=t-1) {
                        int n=0;
                        for(Mask a=S;a;a&=a-1)
                            n+=!!(st.allow[first(a)]&bit(first(t)));
                        cost*=n;
                    }
                    sum+=cost;
                    if(sum>=score) break;
                }
                if(done || sum>=score) break;
            }
            if(done) { rem^=bit(i); continue; }
            if(!sum) return;
            if(sum<score) {
                score=sum;
                winner=i;
                chosen=occupied;
                can=eligible;
                left=qty;
            }
        }
        if(winner<0) { finish(); return; }
        Mask S=p.choice[winner];
        for(int k=3;k<=p.total[winner];k++) for(Mask h:cuts.hits[k]) {
            Mask missing=h&~chosen;
            if((missing&~can) || count_bits(missing)>left) continue;
            assign(S,missing,rem^bit(winner),st);
        }
    }

    void check(const Profile& p) {
        profile=&p;
        cap=p.cap;
        State st{};
        st.seen=cuts.seen;
        st.twice=cuts.twice;
        st.spare=cuts.spare;
        for(int x=0;x<14;x++)
            if(cap[x]) st.allow[x]=cuts.free_slots|(st.spare ? cuts.twice : 0);
        search(bit(p.count)-1,st);
    }
};

int main(int argc,char **argv) {
    int lines;
    cin>>lines;
    assert(cin && lines>0);
    Graph graph;
    for(int k=0;k<lines;k++) {
        int u,h,t;
        Profile p{};
        cin>>t>>h>>u;
        for(auto& x:p.cap) cin>>x;
        assert(cin && 0<=u && u<=10 && 0<=h && h<=1);
        assert(u+count_bits(t)+accumulate(p.cap.begin(),p.cap.end(),0)==25);
        if(argc>1 && t!=atoi(argv[1]))continue;
        if(!selections.count(t))init_core(graph,t);
        vector<pair<int,Mask>> order;
        for(Mask s:selections[t]) {
            int v=0,k=0;
            for(Mask a=s;a;a&=a-1) {
                v+=p.cap[first(a)];
                k+=p.cap[first(a)]>0;
            }
            assert(v>=3 && k>=2);
            order.emplace_back(min(offset,v)*16+k,s);
        }
        sort(order.begin(),order.end());
        for(auto [k,s]:order) {
            p.total[p.count]=k/16;
            p.choice[p.count++]=s;
        }
        profiles[t][h][u].push_back(p);
    }

    for(int h=0;h<=1;h++){
        graphs=attempts=nodes=intervals=retries=0;
        LooseGraphs loose_graphs(0,10,h);
        auto run=[h](Graph& padded,int edges,int excess) {
            if((padded.g[0]|padded.g[1]|padded.g[2])!=7)return;
            Graph g;
            for(int i=0;i<offset;i++)g.g[i]=padded.g[i+3]>>3;
            ++graphs;
            Blocking cuts(g,h-excess);
            for(auto& [t,data]:profiles){
                if(data[h][edges].empty())continue;
                init_core(g,t);
                Search search(g,cuts);
                for(const auto& p:data[h][edges]){
                    ++attempts;
                    search.check(p);
                    if(!(attempts%100000))
                        cerr<<"Attempts "<<attempts<<" nodes "<<nodes<<" intervals "<<intervals<<" code "<<t<<" h "<<h<<" loose "<<edges<<endl;
                }
            }
        };
        loose_graphs.all(run);
        cout<<"Loose excess "<<h<<" graphs "<<graphs<<" profiles tried "<<attempts<<" nodes "<<nodes
            <<" interval refutations "<<intervals<<" depth eight "<<retries<<endl;
    }
}
