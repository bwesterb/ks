// 048c,d,f. Input consists of short graph6 records from nauty geng.
// A set of rays, or of vertices in the input graph, fits in one word.
#include "../squared_intervals.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Mask = uint32_t;
using Graph = array<Mask,32>;
int count_bits(Mask m) { return __builtin_popcount(m); }
int first(Mask m) { return __builtin_ctz(m); }
Mask bit(int i) { return Mask(1)<<i; }
#define EACH(i,m) for(int i, rem_##i=(m); rem_##i && (i=first(rem_##i),true); rem_##i&=rem_##i-1)

string line;
int ceiling, hubs, vertices, n, shared, mixed;
Mask bases, leaves, private_rays, active;
Graph adj, slots, incident, initial;
array<int,32> maximum_degree, extra;
vector<Mask> selections;
cosine::Test tester;
long long inputs, profiles, immediate, prices, nodes, intervals;

// A new extra pair is impossible at current graph distance <= 3.
Mask nearby(int i, const Graph& g) {
    Mask r = g[i];
    for(int k=0;k<2;k++) {
        Mask before = r;
        EACH(j,before) r |= g[j];
    }
    return r;
}

// Try every exact selection before imposing extra pairs. Return true on
// finding one which cannot possibly be blocked by any permissible contact.
Graph available;
bool select_rays(Mask left, Mask chosen, bool safe) {
    if (!left) {
        if (safe) return true;
        selections.push_back(chosen);
        return false;
    }
    int best=4;
    Mask options=0;
    EACH(i,left) {
        Mask row=slots[i];
        EACH(j,slots[i]) if (incident[j]&~left) row^=bit(j);
        int size=count_bits(row);
        if (size<best) {
            if (!size) return false;
            best=size;
            options=row;
        }
    }
    EACH(j,options) {
        Mask mark=active&bit(j);
        if (select_rays(left^incident[j], chosen|mark,
                        safe && (!mark || !(chosen&available[j])))) return true;
    }
    return false;
}

// A weighted union bound for 048c. Each selection contributes its price
// to every pair which might block it. Two different groups support at
// most one blocking pair, and each group also has a total degree bound.
bool price_test(Mask exceptional) {
    sort(selections.begin(),selections.end(),[](Mask x,Mask y){
        return count_bits(x)<count_bits(y);
    });
    int k=0;
    for (Mask c:selections) {
        bool redundant=false;
        for (int i=0;i<k;i++) if (!(selections[i]&~c)) {redundant=true;break;}
        if (!redundant) selections[k++]=c;
    }
    selections.resize(k);
    long long price[32][32]{}, total=0;
    for (Mask c:selections) {
        int ways=0;
        EACH(i,c) ways+=count_bits(c&available[i]);
        assert(ways>0);
        int weight=100000/ways;
        total+=weight;
        EACH(i,c) EACH(j,c&available[i]) price[i][j]+=weight;
    }
    Mask groups[32];
    int budget[32], size=0;
    EACH(i,exceptional) {
        groups[size]=bit(i);
        budget[size++]=extra[i];
    }
    EACH(i,bases) if (slots[i]&private_rays) {
        Mask p=slots[i]&private_rays, h=slots[i]&exceptional;
        groups[size]=p;
        budget[size++]=2*count_bits(p)-(h ? extra[first(h)] : 0);
    }
    long long upper=0;
    for (int x=0;x<size;x++) {
        long long group[32]{}, add[16]{}, per_ray=0;
        int q=0;
        EACH(i,groups[x]) {
            long long row[32]{};
            for (int y=0;y<size;y++) EACH(j,groups[y]) {
                row[y]=max(row[y],price[i][j]);
                group[y]=max(group[y],price[i][j]);
            }
            sort(row,row+size,greater<long long>());
            per_ray+=row[0];
            for (int j=1;j<extra[i];j++) add[q++]=row[j];
        }
        int spare=budget[x]-count_bits(groups[x]);
        assert(spare>=0 && spare<=q);
        sort(add,add+q,greater<long long>());
        per_ray=accumulate(add,add+spare,per_ray);
        sort(group,group+size,greater<long long>());
        long long per_group=accumulate(group,group+budget[x],0LL);
        upper+=min(per_group,per_ray);
    }
    return upper<2*total;
}

// A branch gives some extra pairs g and some pairs excluded by earlier
// siblings. Every remaining selection must contain a new permissible pair.
bool eliminate(Graph& g, Graph banned) {
    ++nodes;
    int degree[32]{};
    Mask room=active;
    for (int i=0;i<n;i++) {
        degree[i]=count_bits(g[i]);
        if (degree[i]>=maximum_degree[i]) room&=~bit(i);
    }
    EACH(b,bases) {
        int slack=ceiling;
        EACH(i,slots[b]) slack-=max(3,degree[i]);
        if (slack<0) return true;
        if (!slack) EACH(i,slots[b]) if (degree[i]>=3) room&=~bit(i);
    }
    if (ceiling==13) {
        for (int i=0;i<n;i++) EACH(j,g[i]&~initial[i]) {
            int sum=degree[i]+degree[j];
            if (sum>10) return true;
            if (sum==10) room&=~bit(i);
        }
    }
    Graph possible{};
    EACH(i,room) {
        possible[i]=room&~banned[i]&~nearby(i,g);
        if (ceiling==13) EACH(j,possible[i]) {
            if (degree[i]+degree[j]+2>10) possible[i]^=bit(j);
        }
    }
    int best=10000;
    Mask choice=0;
    for (Mask c:selections) {
        int ways=0;
        bool skip=false;
        EACH(i,c) {
            if (g[i]&c) { skip=true; break; }
            ways+=count_bits(c&possible[i]);
            if (ways>=best) { skip=true; break; }
        }
        if (!skip) {
            if (!ways) return true;
            best=ways;
            choice=c;
            if (ways==2) break;
        }
    }
    if (!choice) {
        ++intervals;
        return tester.refuted(n,g.data(),1);
    }
    EACH(i,choice) EACH(j,choice&possible[i]&(bit(i)-1)) {
        g[i]|=bit(j); g[j]|=bit(i);
        if (!eliminate(g,banned)) return false;
        g[i]^=bit(j); g[j]^=bit(i);
        banned[i]|=bit(j); banned[j]|=bit(i);
    }
    return true;
}

void test(Mask exceptional=0) {
    ++profiles;
    active = ceiling==12 ? private_rays|exceptional : bit(n)-1;
    for (int i=0;i<n;i++) {
        available[i]=active&~nearby(i,initial);
        maximum_degree[i]=ceiling==12 ? count_bits(initial[i])+extra[i] : ceiling-6;
    }
    selections.clear();
    if (select_rays(bases,0,true)) { ++immediate; return; }
    if (ceiling==12 && price_test(exceptional)) { ++prices; return; }
    Graph g=initial;
    if (!eliminate(g,Graph{})) {
        cerr<<"Unresolved graph "<<line<<" bases "<<bases<<" exceptional "<<exceptional<<'\n';
        exit(1);
    }
}

// 048c. Mark the matching of exceptional edges. Leaf-to-leaf edges may
// have one or two extra neighbours. Other exceptional edges have one.
void mark(Mask remaining, Mask exceptional, Mask busy, int m) {
    if (!remaining) {
        if (m<3 || count_bits(private_rays)<2*m+m%2) return;
        int value=155524*(6*vertices-2*mixed)-218110*m-226524*(m%2);
        if (value<10000000) return;
        EACH(b,bases) {
            Mask h=slots[b]&exceptional, p=slots[b]&private_rays;
            int limit=count_bits(p)+1-(h ? extra[first(h)] : 0);
            EACH(i,p) extra[i]=limit;
        }
        test(exceptional);
        return;
    }
    int i=first(remaining);
    remaining^=bit(i);
    Mask e=incident[i];
    int leaf_count=count_bits(e&leaves);
    if (!leaf_count) mark(remaining,exceptional,busy,m);
    if (e&busy) return;
    for (int d=1;d<=(leaf_count==2 ? 2 : 1);d++) {
        extra[i]=d;
        mark(remaining,exceptional|bit(i),busy|e,m+d);
    }
    extra[i]=0;
}

// The auxiliary vertices stand for rays of multiplicity three. The
// ordinary base-base edges stand for rays of multiplicity two.
void build(Mask auxiliary) {
    bases=(bit(vertices)-1)^auxiliary;
    slots.fill(0);
    n=0;
    EACH(i,auxiliary) {
        assert(!(adj[i]&auxiliary));
        incident[n]=adj[i];
        EACH(j,adj[i]) slots[j]|=bit(n);
        ++n;
    }
    EACH(j,bases) EACH(i,adj[j]&bases&(bit(j)-1)) {
        incident[n]=bit(i)|bit(j);
        slots[i]|=bit(n); slots[j]|=bit(n);
        ++n;
    }
    shared=n;
    EACH(i,bases) while (count_bits(slots[i])<3) {
        assert(n<30);
        incident[n]=bit(i);
        slots[i]|=bit(n++);
    }
    assert(n<=30 && n>0);
    private_rays=bit(n)-bit(shared);
    initial.fill(0);
    EACH(b,bases) EACH(i,slots[b]) initial[i]|=slots[b]^bit(i);
    if (ceiling==13) {
        assert(n>=23 && n<=25);
        for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
            if (count_bits(initial[i]&initial[j])>1) return;
        }
        test();
        return;
    }
    assert(hubs==0 && count_bits(private_rays)>=7);
    Mask low=0, possible=0;
    leaves=0;
    EACH(i,bases) {
        int d=count_bits(adj[i]);
        if (d==1) leaves|=bit(i);
        if (d==1 || d==2) low|=bit(i);
    }
    mixed=count_bits(low);
    for (int i=0;i<shared;i++) if (!(incident[i]&~low)) possible|=bit(i);
    extra.fill(0);
    mark(possible,0,0,0);
}

void choose_hubs(Mask options, Mask picked, int left) {
    if (!left) { build(picked); return; }
    EACH(i,options) choose_hubs(options&(bit(i)-1),picked|bit(i),left-1);
}

void read_graph() {
    vertices=line[0]-63;
    assert(vertices>=11 && vertices<=17);
    int offset=0;
    adj.fill(0);
    for (int j=1;j<vertices;j++) for (int i=0;i<j;i++,offset++) {
        if ((line.at(1+offset/6)-63)&(32>>(offset%6))) {
            adj[i]|=bit(j);
            adj[j]|=bit(i);
        }
    }
    Mask cubic=0, options=0;
    for (int i=0;i<vertices;i++) {
        assert(count_bits(adj[i])<=3);
        if (count_bits(adj[i])==3) cubic|=bit(i);
    }
    EACH(i,cubic) if (!(adj[i]&cubic)) options|=bit(i);
    choose_hubs(options,0,hubs);
}

int main(int argc,char** argv) {
    assert(argc==3);
    ceiling=atoi(argv[1]);
    hubs=atoi(argv[2]);
    assert((ceiling==12 && hubs==0) || (ceiling==13 && hubs>=0 && hubs<=3));
    while (cin>>line) { ++inputs; read_graph(); }
    assert(inputs);
    cout<<inputs<<' '<<profiles<<' '<<immediate<<' '<<prices<<' '<<nodes<<' '<<intervals<<'\n';
}
