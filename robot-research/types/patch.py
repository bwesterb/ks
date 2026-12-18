s=open('../comp8/ks.cpp').read()
def rep(a,b,cnt=1):
    global s
    assert s.count(a)==cnt,(a,s.count(a))
    s=s.replace(a,b)
rep('''static bool verbose = false;''','''static bool verbose = false;
// boundary: K ordered boundary vertices, adjacency pattern adjPat (bit 0: pair
// 01, bit 1: pair 02, bit 2: pair 12), Fmask: set of forbidden boundary
// patterns (bit p, p = sum c(v_i) << i).
static int K = 0, adjPat = 0, extraV = 0;
static unsigned Fmask = 0;
static long candCap = 0;
static bool capped = false;
static inline int pairBit(int i, int j) { return i == 0 ? (j == 1 ? 0 : 1) : 2; }''')
rep('''static void process(const Structure& s) {
    nStruct++;
    if (enumOnly) return;
    int n = s.nv;''','''static void process(const Structure& s0) {
    nStruct++;
    if (enumOnly || capped) return;
    Structure s = s0;
    for (int e = 0; e < extraV; e++) { s.adj[s.nv] = 0; s.deg[s.nv] = 0; s.nv++; }
    int n = s.nv;''')
rep('''                std::vector<int> c;
                mask T = f.T;
                for (mask t = T; t; t &= t - 1) {
                    int u = __builtin_ctz(t);
                    for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1) {
                        int v = __builtin_ctz(t2);
                        if (var[u][v]) c.push_back(var[u][v]);
                    }
                }
                if (c.empty()) dead = true;
                clauses.push_back(c);
                st.pop_back();''','''                for (unsigned U = 0; U < (1u << extraV); U++) {
                    mask T = f.T | ((mask)U << (n - extraV));
                    std::vector<int> c;
                    for (mask t = T; t; t &= t - 1) {
                        int u = __builtin_ctz(t);
                        for (mask t2 = t & (t - 1); t2; t2 &= t2 - 1) {
                            int v = __builtin_ctz(t2);
                            if (var[u][v]) c.push_back(var[u][v]);
                        }
                    }
                    for (unsigned p = 0; p < (1u << K); p++) if (Fmask >> p & 1) {
                        std::vector<int> c2 = c;
                        for (int i = 0; i < K; i++)
                            for (int v = 0; v < n; v++)
                                if (((T >> v) & 1) != ((p >> i) & 1)) c2.push_back(SV(i, v));
                        clauses.push_back(c2);
                    }
                }
                st.pop_back();''')
rep('''    for (int u = 0; u < n; u++) var[u][u] = 0;
''','''    for (int u = 0; u < n; u++) var[u][u] = 0;
    auto SV = [&](int i, int v) { return nvars + 1 + i * n + v; };
''')
rep('''    for (int v = 0; v < n && !dead; v++) if (s.deg[v] == 1) {
        std::vector<int> c;
        for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
        if (c.empty()) dead = true;
        clauses.push_back(c);
    }
    if (dead) { nPre++; return; }
''','''    // non-boundary vertices: in a triangle and of degree at least three
    for (int v = 0; v < n && !dead; v++) if (s.deg[v] <= 1) {
        std::vector<int> c;
        for (int i = 0; i < K; i++) c.push_back(SV(i, v));
        if (s.deg[v] == 1)
            for (int w = 0; w < n; w++) if (var[v][w]) c.push_back(var[v][w]);
        clauses.push_back(c);
    }
    // boundary selection: exactly one vertex per index, all distinct
    for (int i = 0; i < K; i++) {
        std::vector<int> c;
        for (int v = 0; v < n; v++) c.push_back(SV(i, v));
        clauses.push_back(c);
        for (int v = 0; v < n; v++) for (int w = v + 1; w < n; w++)
            clauses.push_back({-SV(i, v), -SV(i, w)});
        for (int j = i + 1; j < K; j++) for (int v = 0; v < n; v++)
            clauses.push_back({-SV(i, v), -SV(j, v)});
    }
    // boundary adjacency pattern
    for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) {
        bool want = adjPat >> pairBit(i, j) & 1;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (u != v) {
            bool inB = adj[u] >> v & 1;
            int x = var[u][v];
            if (want) {
                if (inB) continue;
                if (x) clauses.push_back({-SV(i, u), -SV(j, v), x});
                else clauses.push_back({-SV(i, u), -SV(j, v)});
            } else {
                if (inB) clauses.push_back({-SV(i, u), -SV(j, v)});
                else if (x) clauses.push_back({-SV(i, u), -SV(j, v), -x});
            }
        }
    }
''')
rep('''        int aux = nvars;
        for (auto& gp : gens) {''','''        int aux = nvars + K * n;
        for (auto& gp : gens) {''')
rep('''            std::vector<std::pair<int,int>> pr;
            for (int i = 1; i <= nvars; i++) {''','''            std::vector<std::pair<int,int>> pr;
            for (int i = 0; i < K; i++) for (int v = 0; v < n; v++)
                if (gp[v] != v) pr.push_back({SV(i, v), SV(i, gp[v])});
            for (int i = 1; i <= nvars; i++) {''')
rep('''(size_t)40);''','''(size_t)80);''')
rep('''        if (r == 0) { nHard++; printStructure("HARD", s); break; }''','''        if (r == 0) { nHard++; printStructure("HARD", s0); break; }''')
rep('''        nCand++;
        printf("CAND ");
        printG6(ga, n);
        fflush(stdout);
        std::vector<int> bl;
        for (int i : xe) bl.push_back(-i);
        sol.clause(bl);''','''        nCand++;
        printf("CAND ");
        std::vector<int> bl;
        for (int i = 0; i < K; i++) for (int v = 0; v < n; v++) if (sol.val(SV(i, v)) > 0) {
            printf("%s%d", i ? "," : "", v);
            bl.push_back(-SV(i, v));
        }
        printf(" ");
        printG6(ga, n);
        fflush(stdout);
        for (int i : xe) bl.push_back(-i);
        if (candCap && (long)nCand >= candCap) { capped = true; break; }
        sol.clause(bl);''')
rep('''        if (allModels) {''','''        if (0) {''')
rep('''        else if (a == "-f") structFile = argv[++i];''','''        else if (a == "-f") structFile = argv[++i];
        else if (a == "-k") K = atoi(argv[++i]);
        else if (a == "-A") adjPat = atoi(argv[++i]);
        else if (a == "-F") Fmask = strtoul(argv[++i], 0, 0);
        else if (a == "-m") candCap = atol(argv[++i]);''')
rep('''    Structure s;
    if (structFile) processFile(structFile); else gen(s);''','''    int NN = N;
    for (extraV = 0; extraV <= K && extraV <= NN; extraV++) {
        N = NN - extraV;
        Structure s;
        gen(s);
    }
    N = NN;''')
rep('''nLibDead, nCand, nHard, nNauty);''','''nLibDead, nCand, nHard, nNauty);
    fprintf(stderr, "capped=%d\\n", (int)capped);''')
open('kst.cpp','w').write(s)
