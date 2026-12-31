// 056w. Read the capacities from pentagon_profiles.py, one excess class at a time.
#ifdef NDEBUG
#error Enable assertions
#endif
#include "pentagon_loose.hpp"
#include "../squared_intervals.hpp"
#include <iostream>
#include <limits>
#include <tuple>

using namespace std;
using Capacity=array<int,12>;
constexpr Mask perfect=bit(2)|bit(4)|bit(5);
constexpr int offset=18;
struct Profile {
    Capacity cap;
    bool triple;
    Mask choice[17];
    int total[17],count=0;
};
vector<Profile> profiles[3][16];
vector<Mask> selections[3];

void init_core(Graph& g) {
    Mask base[6];
    for(int i=0;i<5;i++) {
        int a=i,b=(i+1)%5,c=5+i;
        g.triple(offset+a,offset+b,offset+c);
        base[i]=bit(a)|bit(b)|bit(c);
    }
    g.triple(23,28,29);
    base[5]=bit(5)|bit(10)|bit(11);
    for(int type=0;type<3;type++) {
        for(Mask c=0;c<4096;c++) {
            bool ok=true;
            for(Mask b:base) if(count_bits(c&b)!=1) ok=false;
            if(type && (c&bit(10)) && (c&bit(type==1 ? 7 : 3))) ok=false;
            if(ok) selections[type].push_back(c);
        }
        assert(selections[type].size()<=17);
    }
}

struct State {
    Mask allow[12]{}; // candidate neighbours of each core ray
    Mask seen,twice;
    int spare;
};

cosine::Test tester;
long long graphs,attempts,nodes,intervals;
bool full(Mask h) { return (h>>first(h))==7 && first(h)%3==0; }

struct Search {
    Graph& g;
    const Cuts& cuts;
    int type;
    const Profile* profile=nullptr;
    Capacity cap;
    Mask used[12]{};
    Mask deny[12][18][12];
    Search(Graph& g,const Cuts& cuts,int type) : g(g),cuts(cuts),type(type) {
        // After adding x-y, a crossing i-j is forbidden if it would make
        // a square with these two crossings and two non-crossing edges.
        for(int x=0;x<12;x++) {
            Mask neighbours=g.g[x+offset]>>offset;
            Mask close=bit(x);
            for(Mask u=neighbours;u;u&=u-1) close|=g.g[offset+first(u)]>>offset;
            for(int y=0;y<18;y++) {
                Mask near=bit(y);
                for(Mask u=g.g[y];u;u&=u-1) near|=g.g[first(u)];
                for(int i=0;i<12;i++)
                    deny[x][y][i]=(x==i ? near : 0)
                        | ((neighbours&bit(i)) ? g.g[y] : 0)
                        | ((close&bit(i)) ? bit(y) : 0);
            }
        }
    }

    bool possible(const State& st) const {
        Mask covered=st.seen;
        for(int x=0;x<12;x++) {
            if(count_bits(st.allow[x])<cap[x]) return false;
            covered|=st.allow[x];
        }
        return covered==loose;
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
        for(int i=0;i<12;i++) child.allow[i]&=~(deny[x][y][i]|block);
        if(!cap[x]) child.allow[x]=0;
        return child;
    }

    void drop(int x,int y) {
        g.drop(x+offset,y);
        used[x]^=bit(y);
        cap[x]++;
    }

    // Final exact test for the selections not treated by small cuts.
    // On a complete obstruction even its current partial graph must embed.
    void finish(const State& st) {
        if(!possible(st)) return;
        int best=10000;
        Mask bx=0,by=0;
        for(Mask S:selections[type]) {
            Mask on=0;
            for(Mask a=S;a;a&=a-1) on|=used[first(a)];
            for(Mask L:cuts.selections) if(!(L&on)) {
                int k=0;
                for(Mask a=S;a;a&=a-1) k+=count_bits(st.allow[first(a)]&L);
                if(k==0) return;
                if(k<best) { best=k; bx=S; by=L; }
            }
        }
        if(!bx) {
            ++intervals;
            if(tester.refuted(30,g.g,2)) return;
            for(Mask a:g.g) cerr<<a<<" ";
            cerr<<"\n";
            assert(false && "Unresolved graph");
        }
        for(Mask a=bx;a;a&=a-1) {
            int x=first(a);
            for(Mask b=st.allow[x]&by;b;b&=b-1) {
                int y=first(b);
                if(g.square(x+offset,y)) continue;
                finish(add(st,x,y));
                drop(x,y);
            }
        }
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

    // Filter the small cuts. The score serves only to pick a branching order.
    void search(Mask rem,const State& st) {
        ++nodes;
        if(!possible(st)) return;
        const Profile& p=*profile;
        int winner=-1,left=0;
        unsigned score=numeric_limits<unsigned>::max();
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
            unsigned sum=0;
            bool done=false;
            for(int k=3;k<=p.total[i];k++) {
                for(Mask h:cuts.hits[k]) {
                    if(h&~(occupied|eligible)) continue;
                    if(!p.triple && S==perfect && k==3 && full(h)) continue;
                    Mask need=h&~occupied;
                    if(!need) { done=true; break; }
                    int r=count_bits(need);
                    if(r>qty || (k==3 && r>active && full(h))) continue;
                    unsigned cost=1;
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
        if(winner<0) { finish(st); return; }
        Mask S=p.choice[winner];
        for(int k=3;k<=p.total[winner];k++) for(Mask h:cuts.hits[k]) {
            if(!p.triple && S==perfect && k==3 && full(h)) continue;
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
        for(int x=0;x<12;x++)
            if(cap[x]) st.allow[x]=cuts.free_slots|(st.spare ? cuts.twice : 0);
        search(bit(p.count)-1,st);
    }
};

int main() {
    int lines,limit=-1,low=16,high=-1;
    cin>>lines;
    assert(cin && lines>0);
    vector<tuple<int,int,Capacity,bool>> input;
    for(int k=0;k<lines;k++) {
        int u,h,t,b;
        Capacity cap;
        cin>>u>>h>>t;
        for(auto& x:cap) cin>>x;
        cin>>b;
        assert(cin && 0<=u && u<=15 && 0<=h && h<=1 && 0<=t && t<=2);
        if(k==0) limit=h;
        assert(h==limit && u+int(t!=0)+accumulate(cap.begin(),cap.end(),0)==26);
        low=min(low,u);
        high=max(high,u);
        input.emplace_back(u,t,cap,bool(b));
    }
    LooseGraphs loose_graphs(low,high,limit);
    init_core(loose_graphs.graph);
    for(const auto& [u,t,cap,triple]:input) {
        Profile p{};
        p.cap=cap;
        p.triple=triple;
        vector<pair<int,Mask>> order;
        for(Mask s:selections[t]) {
            int v=0,k=0;
            for(Mask a=s;a;a&=a-1) {
                v+=cap[first(a)];
                k+=cap[first(a)]>0;
            }
            assert(v>=3 && k>=2);
            if(v<=cut_limit) order.emplace_back(v*16+k,s);
        }
        sort(order.begin(),order.end());
        for(auto [k,s]:order) {
            p.total[p.count]=k/16;
            p.choice[p.count++]=s;
        }
        profiles[t][u].push_back(p);
    }

    auto run=[limit](Graph& g,int edges,int excess) {
        ++graphs;
        Cuts cuts(g,limit-excess);
        bool short_cut=false;
        for(Mask h:cuts.hits[3]) if(!full(h)) short_cut=true;
        for(int t=0;t<3;t++) {
            if(profiles[t][edges].empty()) continue;
            int v=t==1 ? 7 : 3;
            if(t) g.add(offset+v,28);
            Search search(g,cuts,t);
            for(const auto& p:profiles[t][edges]) {
                if(p.cap[2]+p.cap[4]+p.cap[5]==3 && !p.triple && !short_cut)
                    continue;
                ++attempts;
                search.check(p);
            }
            if(t) g.drop(offset+v,28);
        }
    };
    loose_graphs.all(run);
    cout<<"Graphs "<<graphs<<" profiles tried "<<attempts<<" nodes "<<nodes
        <<" interval refutations "<<intervals<<"\n";
}
