// The last five-cycle case of 041e. Each row gives the options used
// in the three prohibitions to the other bases, in increasing order.
// Option 2 is reserved for the prohibition with one of e,f.
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

using Row = array<int,3>;
vector<Row> patterns;
array<Row,4> row;
int cycle[5], cut;
long long starts, common;

bool place(int n, const vector<int>& choices) {
    if (n==5) return true;
    for (int p:choices) {
        bool ok=true;
        for (int i=0;i<n;i++) {
            bool adjacent = (i+1==n || (i==0 && n==4));
            if (__builtin_popcount(cycle[i]&p) > (adjacent ? 0 : 1)) ok=false;
        }
        if (!ok) continue;
        cycle[n]=p;
        if (place(n+1,choices)) return true;
    }
    return false;
}

bool failure() {
    ++starts;
    vector<int> selections[2];
    for (int i=0;i<81;i++) {
        int a[4], z=i, mask=0;
        for (int j=0;j<4;j++) {
            a[j]=z%3;
            z/=3;
            mask|=1<<(3*j+a[j]);
        }
        bool ok=true;
        for (int j=0;j<4;j++) for (int k=0;k<j;k++)
            if (a[k]==row[k][j-1] && a[j]==row[j][k]) ok=false;
        if (!ok) continue;
        for (int j=0;j<2;j++) {
            bool good=true;
            for (int u=0;u<4;u++)
                if ((u>=cut)==j && a[u]==2) good=false;
            if (good) selections[j].push_back(mask);
        }
    }

    // t=0 means no hit on e,f. t=1,2 means a hit on e or f.
    // Keep minimal masks on the other four bases for each fixed t.
    vector<int> choices;
    for (int t=0;t<3;t++) {
        vector<int> minimal;
        for (int i=0;i<256;i++) {
            int m=0;
            for (int j=0;j<4;j++) {
                int c=(i>>(2*j))&3;
                if (c) m|=1<<(3*j+c-1);
            }
            bool ok=true;
            for (int j=0;j<2;j++) if (t!=j+1)
                for (int b:selections[j]) if (!(b&m)) ok=false;
            if (!ok) continue;
            for (int h:minimal) if ((m&h)==h) ok=false;
            if (!ok) continue;
            minimal.push_back(m);
            choices.push_back(m | (t ? 1<<(11+t) : 0));
        }
        if (!t && minimal.empty()) return false;
    }
    ++common;
    // Some boundary option avoids e and f by oddness. Put it first.
    for (int y:choices) if (y<4096) {
        cycle[0]=y;
        if (place(1,choices)) return true;
    }
    return false;
}

void run(int i) {
    if (i==4) {
        if (failure()) {
            cerr<<"Unresolved prohibitions at cut "<<cut<<'\n';
            for (auto r:row) cerr<<r[0]<<r[1]<<r[2]<<'\n';
            exit(1);
        }
        return;
    }
    for (auto r:patterns) { row[i]=r; run(i+1); }
}

int main() {
    for (int a=0;a<27;a++) {
        int x=a,u=0;
        Row r;
        for (int j=0;j<3;j++) { r[j]=x%3; x/=3; }
        for (int y:r) if (y!=2) { u=y; break; }
        if (!u) patterns.push_back(r);
    }
    assert(patterns.size()==14);
    for (cut=0;cut<=2;cut++) {
        starts=common=0;
        run(0);
        cout<<cut<<' '<<starts<<' '<<common<<'\n';
    }
}
