// See 072l. Attach the covered part of R to a component on fifteen rays.
// Usage: covered_contacts <file from fifteen.py> < <list of covered graphs>
#include "../squared_intervals.hpp"
#include <bit>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using cosine::Mask;
using cosine::bit;
#define FOR(i,m) for (Mask t_##i=(m), i; t_##i && (i=std::countr_zero(t_##i),true); t_##i&=t_##i-1)

struct Outside {
    int n=0;
    Mask g[16]{}, equal[16]{}, implies[16]{};
    int label[16]{};
    std::vector<Mask> sets, triples;
    bool proper=false;

    // equal[i] consists of vertices with the same label as i
    // in every proper labelling. Store the last labelling too.
    void labels(int d, Mask a=0, Mask b=0, Mask c=0) {
        if (d==n) {
            proper=true;
            FOR(i,a) { equal[i]&=a; label[i]=0; }
            FOR(i,b) { equal[i]&=b; label[i]=1; }
            FOR(i,c) { equal[i]&=c; label[i]=2; }
            return;
        }
        if (!(g[d]&a)) labels(d+1,a|bit(d),b,c);
        if (a && !(g[d]&b)) labels(d+1,a,b|bit(d),c);
        if (b && !(g[d]&c)) labels(d+1,a,b,c|bit(d));
    }

    void colour(Mask yes=0, Mask no=0) {
        for (Mask t:triples) if (!(t&yes)) {
            FOR(i,t&~no) colour(yes|bit(i),no|g[i]);
            return;
        }
        sets.push_back(yes);
        FOR(i,yes) implies[i]&=yes;
    }

    void read(std::istringstream &f) {
        Mask w;
        while (f>>w) {
            assert(n<16);
            g[n++]=w;
        }
        assert(n>=3);
        Mask covered=0;
        for (int i=0;i<n;++i) {
            equal[i]=implies[i]=bit(n)-1;
            FOR(j,g[i]&(bit(i)-1)) if (Mask s=g[i]&g[j]&(bit(j)-1)) {
                triples.push_back(s|bit(i)|bit(j));
                covered|=triples.back();
            }
        }
        assert(covered==bit(n)-1);
        labels(0);
        if (proper) colour();
    }
};

struct Pattern {
    int k,u;
    Mask g[15], group[10], differs[9]{};
    int which[9]{}, image[9]{}, size[9]{};
    bool ok[10][512]{};
    long long complete=0, joined=0, first=0, left=0;

    void read(std::istringstream &f) {
        int count;
        f>>k>>u>>count;
        assert(3<=k && k<=9 && 0<=u && u<=1 && count>0);
        for (Mask &w:g) f>>w;
        for (int i=0;i<k+u;++i) f>>group[i];
        for (int j=0;j<count;++j) {
            Mask v;
            f>>v;
            assert(v<bit(k));
            for (int i=0;i<=k;++i) ok[i][v&(bit(i)-1)]=true;
            FOR(i,v) differs[i]|=(bit(k)-1)^v;
        }
        Mask all=0;
        for (int i=0;i<3;++i) {
            Mask c;
            f>>c;
            assert(!(c&all) && c<bit(k));
            all|=c;
            FOR(j,c) { which[j]=i; size[j]=std::popcount(c); }
        }
        assert(f && all==bit(k)-1);
    }

    void finish(const Outside& r) {
        ++complete;
        Mask h[31]{};
        for (int i=0;i<15;++i) h[i]=g[i];
        for (int i=0;i<r.n;++i) h[i+15]=r.g[i]<<15;
        for (int i=0;i<k+u;++i) {
            // Uncovered outside rays retain only their known contacts.
            int j=15+(i<k ? image[i] : r.n+i-k);
            h[j]|=group[i];
            FOR(y,group[i]) h[y]|=bit(j);
        }
        int n=15+r.n+u;
        for (int i=0;i<n;++i) {
            if (!u && std::popcount(h[i])<3) return;
            for (int j=0;j<i;++j) if (std::popcount(h[i]&h[j])>1) return;
        }
        ++joined;
        cosine::Test test;
        if (test.refuted(n,h,0)) return;
        ++first;
        if (test.refuted(n,h,1)) return;
        ++left;
    }

    void visit(const Outside& r, int d=0, Mask used=0) {
        if (d==k) { finish(r); return; }
        Mask options=(bit(r.n)-1)^used;
        for (int j=0;j<d;++j) {
            int a=image[j];
            if (!(differs[j]&bit(d))) options&=r.implies[a];
            if (which[j]==which[d]) options&=r.equal[a];
            else options&=~r.equal[a];
        }
        FOR(i,options) {
            if (std::popcount(r.equal[i])<size[d]) continue;
            bool good=true;
            for (int j=0;j<d;++j) {
                int a=image[j];
                if (!(differs[d]&bit(j)) && !(r.implies[i]&bit(a))) good=false;
                if ((which[j]==which[d])!=(r.label[i]==r.label[a])) good=false;
                if (r.g[i]&bit(a)) {
                    FOR(t,group[j]) if (g[t]&group[d]) good=false;
                }
            }
            if (!good) continue;
            image[d]=i;
            for (auto z:r.sets) {
                Mask w=0;
                for (int j=0;j<=d;++j) if (z&bit(image[j])) w|=bit(j);
                if (!ok[d+1][w]) { good=false; break; }
            }
            if (good) visit(r,d+1,used|bit(i));
        }
    }
};

int main(int argc, char **argv) {
    assert(argc==2);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string line;
    std::vector<Pattern> patterns;
    std::ifstream in(argv[1]);
    while (std::getline(in,line)) {
        std::istringstream f(line);
        Pattern p{};
        p.read(f);
        patterns.push_back(p);
    }
    assert(in.eof() && patterns.size()==39);
    int seen=0, failed=0;
    while (std::getline(std::cin,line)) {
        std::istringstream f(line);
        Outside r;
        r.read(f);
        ++seen;
        if (!r.proper) { ++failed; continue; } // 073
        for (auto &p:patterns) if (r.n+p.u<=16) p.visit(r);
    }
    long long complete=0,joined=0,first=0,left=0;
    for (auto &p:patterns) {
        complete+=p.complete;
        joined+=p.joined;
        first+=p.first;
        left+=p.left;
    }
    std::cout<<seen<<" "<<failed<<" "<<complete<<" "<<joined<<" "<<first<<" "<<left<<"\n";
    assert(std::cin.eof() && seen==551519 && failed==2439 && left==0);
}
