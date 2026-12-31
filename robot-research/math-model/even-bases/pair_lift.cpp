// Lift one of the oriented 28-ray tables to a larger partial graph.
// The graph's preferred ray orientations can change on adding edges.
#define PAIR_LIFT
#include "singleton_extensions.cpp"

namespace {
bool extend(Affine& a, const string& signs) {
    constexpr int n=28;
    assert(a.G.n>=n && signs.size()==n*(n-1)/2);
    Mask P[n]{},label[n]{};
    auto old=[&](int i,int j) {
        if (i<j) swap(i,j);
        return signs[i*(i-1)/2+j];
    };
    // Along a spanning forest of commonly signed entries recover
    // the affine sign switches P, choosing zero at each forest root.
    for (int i=0; i<n; i++) if (!label[i]) {
        label[i]=i+1;
        Mask q=bit(i);
        while (q) {
            int x=first(q);
            q&=q-1;
            for (int y=0; y<n; y++) if (y!=x && !label[y]) {
                char s=old(x,y);
                Mask t=a.D[x][y];
                if (s=='?' || s=='0' || !t || t==a.missing) continue;
                P[y]=P[x]^(t^a.mark)^(s=='-');
                label[y]=i+1;
                q|=bit(y);
            }
        }
    }
    for (int i=1; i<n; i++) for (int j=0; j<i; j++) {
        char s=old(i,j);
        Mask t=a.D[i][j];
        if (s=='?') continue;
        if (s=='0') {
            if (t && t!=a.missing) return false;
            a.D[i][j]=a.D[j][i]=0;
            continue;
        }
        if (!t) return false;
        if (label[i]!=label[j]) continue;
        Mask u=a.mark|((s=='-')^P[i]^P[j]);
        if (t==a.missing) a.D[i][j]=a.D[j][i]=u;
        // A singleton affine clause requires its form to equal one,
        // hence the complement of the difference encodes equality.
        else if (u!=t) a.clauses.push_back({0,0,u^t^1});
    }
    return true;
}
}

int main(int argc,char** argv) {
    use_logs=argc==2 && string(argv[1])=="log-signed";
    include_signs=use_logs || (argc==2 && string(argv[1])=="signed");
    use_order=include_signs;
    uint64_t total=0,consistent=0,tried=0,passed=0;
    string s,t;
    while (cin>>s>>t) {
        total++;
        ShortGraph G(s);
        if (!G.paths()) continue;
        Affine a(G);
        if (!extend(a,t)) continue;
        consistent++;
        a.visit({},s);
        tried+=a.tried;
        passed+=a.passed;
    }
    cerr<<"lists "<<total<<", paths consistent "<<consistent
        <<", assignments "<<tried<<", passed "<<passed<<'\n';
}
