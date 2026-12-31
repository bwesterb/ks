// 057zzam. Connected cubic dual graphs of girth at least five.
// Use the relabelling routine of 051k.
#define main oldmain
#include "../connectivity/degree_four.cpp"
#undef main
namespace {
#ifdef EVEN_TWENTY
constexpr int T=20;
#else
constexpr int T=18;
#endif
set<Graph> seen;
uint64_t nodes=0;
long long answer[T+1]{};

// The graph6 output is the line graph, one ray per dual edge.
void emit(const Graph& g,int n) {
    vector<Mask> edges;
    for (int x=0;x<n;x++) for (Mask t=g[x]&(bit(x)-1);t;t&=t-1)
        edges.push_back(bit(x)|bit(first(t)));
    int m=edges.size(), z=0;
    string s(1+(m*(m-1)+11)/12,'?');
    s[0]+=m;
    for (int i=1;i<m;i++) for (int j=0;j<i;j++,z++)
        if (edges[i]&edges[j]) s[1+z/6]+=1<<(5-z%6);
    cout<<s<<"\n";
}

void visit(const Graph& g,int n) {
    nodes++;
    if (!seen.insert(key(g,n)).second) return;
    int i=0;
    while (i<n && size_of(g[i])==3) i++;
    if (i==n) {
        answer[n]++;
        emit(g,n);
        return;
    }
    // Complete vertex i. Old neighbours precede new ones.
    auto add=[&](auto&& self,const Graph& z,int n,int j)->void {
        if (size_of(z[i])==3) {
            visit(z,n);
            return;
        }
        Mask forbid=z[i]|neighbours(z,z[i]);
        forbid|=neighbours(z,forbid);
        for (int a=j;a<=n && a<T;a++) if (size_of(z[a])<3 && !(forbid&bit(a))) {
            Graph h=z;
            link(h,i,a);
            self(self,h,max(n,a+1),a+1);
        }
    };
    add(add,g,n,i+1);
}
}
int main() {
    visit(Graph{},1);
    for (int i=0;i<=T;i++) if (answer[i]) cerr<<i<<" "<<answer[i]<<"\n";
    cerr<<"seen "<<seen.size()<<" nodes "<<nodes<<"\n";
}
