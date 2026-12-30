// 041f, Lemma 1. Independent representatives for a short list and singleton bases.
#include <cstdlib>
#include <iostream>
#include <string>
#include "../squared_intervals.hpp"

using namespace std;
using cosine::Mask;
using cosine::bit;
using Row = array<int,5>;
using Graph = array<Mask,31>;
constexpr int slot(int i,int j) { return 3*i+j; }
constexpr Mask triple_mask(int i) { return Mask(7)<<slot(i,0); }
void edge(Graph& g,int a,int b) { g[a]|=bit(b); g[b]|=bit(a); }
void triple(Graph& g,int a,int b,int c) { edge(g,a,b); edge(g,b,c); edge(g,c,a); }
bool square(const Graph& g,int n) {
    for (int i=0;i<n;++i) for (int j=0;j<i;++j)
        if (__builtin_popcount(g[i]&g[j])>1) return true;
    return false;
}
enum Kind { FREE, ADJACENT, PENTAGON, OPPOSITE, THETA };
Kind kind;
int k, q;
Row size_of{}, row[5];
bool contact[5][5];
Graph base_graph;
Mask hits[5];
vector<Mask> assignments, supports;
cosine::Test test;
long long inputs, valid, have_supports, checks;

[[noreturn]] void unknown() {
    cerr<<"Unresolved boundary problem\n";
    exit(1);
}

// Slots of the singleton bases have labels 0,...,3k-1. Attach the
// indicated extra bases and the required edges in the chosen supports.
void refute() {
    Graph g=base_graph;
    int a=3*k, c=a+5, n;
    if (kind==PENTAGON || kind==OPPOSITE) {
        n=c+5;
        for (int i=0;i<5;++i) triple(g,a+i,c+i,c+(i+1)%5);
    } else if (kind==THETA) {
        n=c+8;
        triple(g,c,c+1,c+2);
        triple(g,c+3,c+4,c+5);
        triple(g,c,c+6,a);
        triple(g,c+3,c+6,a+1);
        triple(g,c+1,c+4,a+2);
        triple(g,c+2,c+7,a+3);
        triple(g,c+5,c+7,a+4);
    } else {
        // For the abstract list types the support constraints alone suffice.
        unknown();
    }
    for (int i=0;i<q;++i) {
        int u=a+i;
        if (kind==OPPOSITE && i==2) u=a+3;
        if (kind==THETA && i>0) u=a+i+1;
        for (Mask t=hits[i];t;t&=t-1) edge(g,u,__builtin_ctz(t));
    }
    if (square(g,n)) return;
    ++checks;
    if (!test.refuted(n,g.data(),1)) unknown();
}

bool consecutive(int i,int j) {
    if (kind==PENTAGON) return i+1==j || (i==0 && j==4);
    return (kind==ADJACENT || kind==OPPOSITE) && i==0 && j==1;
}

// Do not require distinct masks. The same singleton slot may be hit
// by several rays. Two distinct rays cannot have two common neighbours.
void pack(int i) {
    if (i==q) { refute(); return; }
    if (i>=5) unknown();
    for (Mask m:supports) {
        // Rotate and, if necessary, reverse the freely labelled five-cycle.
        if (kind==PENTAGON && i>0 && m<hits[0]) continue;
        if (kind==PENTAGON && i==4 && m<hits[1]) continue;
        bool ok=true;
        for (int j=0;j<i;++j)
            if (__builtin_popcount(m&hits[j])>(consecutive(j,i)?0:1)) ok=false;
        if (!ok) continue;
        hits[i]=m;
        pack(i+1);
    }
}

// Enumerate minimal sets hitting all independent singleton assignments.
// At most one slot may be hit in each singleton base.
void cover(Mask taken,Mask allowed) {
    for (Mask a:assignments) if (!(a&taken)) {
        for (Mask t=a&allowed;t;t&=t-1) {
            int v=__builtin_ctz(t);
            allowed^=bit(v);
            cover(taken|bit(v),allowed&~triple_mask(v/3));
        }
        return;
    }
    for (Mask t=taken;t;t&=t-1) {
        Mask sub=taken^bit(__builtin_ctz(t));
        bool smaller=true;
        for (Mask a:assignments) if (!(sub&a)) { smaller=false; break; }
        if (smaller) return;
    }
    for (int x=0;x<3*k;++x)
        if (__builtin_popcount(base_graph[x]&taken)>1) return;
    supports.push_back(taken);
}

void choose(int i,Mask chosen) {
    if (i==k) { assignments.push_back(chosen); return; }
    if (i>=5) unknown();
    for (int j=0;j<size_of[i];++j) {
        int u=slot(i,j);
        if (!(base_graph[u]&chosen)) choose(i+1,chosen|bit(u));
    }
}

void inspect() {
    ++inputs;
    base_graph.fill(0);
    Mask available=0;
    for (int i=0;i<k;++i) {
        triple(base_graph,slot(i,0),slot(i,1),slot(i,2));
        available|=(bit(size_of[i])-1)<<slot(i,0);
        for (int j=0;j<i;++j) if (contact[i][j])
            edge(base_graph,slot(i,row[i][j]),slot(j,row[j][i]));
    }
    if (square(base_graph,3*k)) return;
    ++valid;
    assignments.clear();
    choose(0,0);
    if (assignments.empty()) unknown();
    supports.clear();
    cover(0,available);
    if (supports.empty()) return;
    ++have_supports;
    pack(0);
}

// A contact between bases i and j uses slot row[i][j] on side i.
// Within each row introduce used slots in order of first appearance.
void rows(int i,int j,int next) {
    if (i==k) { inspect(); return; }
    if (j==k) { rows(i+1,0,0); return; }
    if (i>=5 || j>=5) unknown();
    if (!contact[i][j]) { rows(i,j+1,next); return; }
    for (int a=0;a<=next && a<size_of[i];++a) {
        row[i][j]=a;
        rows(i,j+1,max(next,a+1));
    }
}

void run(const string& sizes,int count,Kind type,const char* name) {
    k=int(sizes.size());
    q=count;
    kind=type;
    inputs=valid=have_supports=checks=0;
    for (int i=0;i<k;++i) size_of[i]=sizes[i]-'0';
    for (Mask m=0;m<bit(k*(k-1)/2);++m) {
        int t=0;
        for (int i=0;i<k;++i) for (int j=0;j<i;++j)
            contact[i][j]=contact[j][i]=bool(m&bit(t++));
        rows(0,0,0);
    }
    cout<<sizes<<' '<<name<<' '<<inputs<<' '<<valid<<' '
        <<have_supports<<' '<<checks<<endl;
}

int main() {
    cout<<"sizes list inputs squarefree supports checks\n";
    run("22333",5,PENTAGON,"P5");
    run("23333",3,OPPOSITE,"P3");
    run("2233",5,ADJACENT,"A5");
    run("2333",4,FREE,"F4");
    run("2333",3,ADJACENT,"A3");
    run("2333",3,THETA,"T3");
    run("223",3,FREE,"F3");
    run("233",2,FREE,"F2");
}
