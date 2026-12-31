// 057zzar. Pair all ordinary slots at each of six centres.
// Emit graph6 for every square-free completed list.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Mask=uint32_t;
int first(Mask a) { return countr_zero(a); }
Mask bit(int a) { return 1u<<a; }
Mask g[30]{},slot[10]{};
vector<Mask> bases;
uint64_t nodes=0,full=0,uncolourable=0;

void link(int i,int j) { g[i]|=bit(j); g[j]|=bit(i); }
void cut(int i,int j) { g[i]^=bit(j); g[j]^=bit(i); }

bool legal(int i,int j) {
    assert(!(g[i]&bit(j)) && popcount(g[i]&g[j])==1);
    for (Mask a=g[i];a;a&=a-1) if (g[first(a)]&g[j]) return false;
    return true;
}

bool colour(Mask selected,Mask forbidden) {
    Mask choices=0;
    for (Mask b:bases) if (!(selected&b)) {
        Mask a=b&~forbidden;
        if (!a) return false;
        if (!choices || popcount(a)<popcount(choices)) choices=a;
    }
    if (!choices) return true;
    for (Mask a=choices;a;a&=a-1)
        if (colour(selected|(a&-a),forbidden|g[first(a)])) return true;
    return false;
}

string code() {
    string t(74,'?');
    t[0]='?'+30;
    for (int i=1,k=0;i<30;i++) for (int j=0;j<i;j++,k++)
        if (g[i]&bit(j)) t[1+k/6]+=1<<(5-k%6);
    return t;
}

void visit(int x,Mask s) {
    nodes++;
    if (x==6) {
        full++;
        uncolourable+=!colour(0,0);
        cout<<code()<<"\n";
        return;
    }
    assert(s);
    int i=first(s);
    for (Mask q=s&(s-1);q;q&=q-1) {
        int j=first(q);
        if (!legal(i,j)) continue;
        link(i,j);
        bases.push_back(bit(x)|bit(i)|bit(j));
        Mask t=s^bit(i)^bit(j);
        if (t) visit(x,t);
        else visit(x+1,slot[x+1]);
        bases.pop_back();
        cut(i,j);
    }
}

void read() {
    fill(begin(g),end(g),0);
    fill(begin(slot),end(slot),0);
    bases.clear();
    for (int i=6;i<30;i++) {
        int u,v;
        if (!(cin>>u>>v)) abort();
        assert(0<=u && u<v && v<10);
        for (int a:{u,v}) {
            slot[a]|=bit(i);
            if (a<6) link(i,a);
        }
    }
    for (int x=0;x<6;x++) assert(popcount(slot[x])==6);
    for (int x=6;x<10;x++) {
        assert(popcount(slot[x])==3);
        bases.push_back(slot[x]);
        for (Mask a=slot[x];a;a&=a-1) g[first(a)]|=slot[x]^bit(first(a));
    }
    for (int i=0;i<30;i++) for (int j=0;j<i;j++)
        if (popcount(g[i]&g[j])>=2) return;
    visit(0,slot[0]);
}

int main() {
    int id;
    while (cin>>id) read();
    cerr<<"nodes "<<nodes<<" full "<<full<<" uncolourable "<<uncolourable<<"\n";
}
