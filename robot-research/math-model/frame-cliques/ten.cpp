// Missing contacts on ten disjoint bases. Run the four parts 4,5,6,8.
#define CONTACT_SIGN_LIBRARY
#include "matching.cpp"
#include <ctime>

constexpr int T=10;
#include "contact_projection.hpp"

struct Search {
    int start;
    int a[T][T]{},M[T][T]{},skip[T]{};
    string initial;
    unordered_map<int,string> keys;
    long long entered[T+1]{},passed[T+1]{};
    int seed_count=0;

    // Canonical key of a complete subfamily on four or five bases,
    // with slots labelled by their first appearance in this order.
    int key(int* p) const {
        int value=0;
        for(int i=0;i<start;i++) {
            int label[3]={-1,-1,-1},next=0;
            for(int j=0;j<start;j++) if(i!=j) {
                int w=a[p[i]][p[j]];
                assert(w>=0 && w<3);
                if(label[w]<0) label[w]=next++;
                value=3*value+label[w];
            }
        }
        return value;
    }

    bool canonical(int d) const {
        for(int m=0;m<1<<(d-start);m++) {
            int p[5]={0,1,2,3,4};
            for(int i=start;i<=d;i++)
                if(i==d || (m>>(i-start)&1)) p[__builtin_ctz(skip[i])]=i;
            auto q=keys.find(key(p));
            if(q==keys.end() || q->second<initial) return false;
        }
        return true;
    }

    void read(const string& s) {
        initial=s;
        assert(int(s.size())==start*start);
        for(int i=0;i<start;i++) for(int j=0;j<start;j++) {
            char t=s[i*start+j];
            a[i][j]=(t<'0'?-1:t-'0');
        }
    }

    void put(int i,int j,int h) {
        M[i][j]=h;
        M[j][i]=reversed_sign[h];
    }

    void output(int n) const {
        for(int i=0;i<n;i++) for(int j=0;j<n;j++)
            cout<<(i==j?'-':a[i][j]<0?'.':char('0'+a[i][j]));
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
            int z=M[i][j];
            cout<<" "<<(z<288?z:z+144);
        }
        cout<<"\n";
    }

    bool good(int d,int i) const {
        for(int k=0;k<i;k++) if(!(skip[d]>>k&1)) {
            if(a[k][i]>=0 && ((a[i][d]==a[i][k])+(a[k][d]==a[k][i])
                +(a[d][i]==a[d][k])>1)) return false;
            if(a[d][i]!=a[d][k]) continue;
            for(int j=0;j<d;j++)
                if(j!=i && j!=k && a[i][d]==a[i][j] &&
                   a[k][d]==a[k][j] && a[j][i]==a[j][k]) return false;
        }
        return true;
    }

    // Ordinary complete seed on start bases.
    void signs(int i=0,int j=1) {
        if(j==start) {solve(start); return;}
        int t=3*a[i][j]+a[j][i];
        Bits h=(i==0?root[t]:~Bits(0));
        if(j==1) h&=-h;
        for(int l=0;l<i && h;l++) h&=third[M[l][i]][M[l][j]][t];
        while(h) {
            int z=__builtin_ctz(h);
            h&=h-1;
            put(i,j,32*t+z);
            if(i+1==j) signs(0,j+1); else signs(i+1,j);
        }
    }

    void solve(int n) {
        entered[n]++;
        int threshold=start==4?8:start==5?7:start==6?6:9;
        if(n>=threshold && !projection.pass(n,a,M)) return;
        if(start==5 && n==7 && !basis_test.pass()) return;
        passed[n]++;
        if(n>=9) output(n);
        if(n==10) return;

        if((start==4 && n<8) || (start==5 && n<7)) {
            // Complete four plus four new missing partners,
            // or complete five plus two new missing partners.
            int first=n==start?0:__builtin_ctz(skip[n-1])+1;
            int last=start-((start==4?8:7)-n);
            for(int i=first;i<=last;i++) extend(n,1<<i);
            return;
        }
        if(start==8 && n==8) {choices(n,3); return;}
        if(n==9) {
            choices(n,2);
            choices(n,3);
            return;
        }
        if(start==4) {
            // Missing triangle and three isolated missing edges.
            for(int i=0;i<4;i++) extend(n,(1<<i)|(1<<(i+4)));
            return;
        }
        if(start==5) {
            // Two nonadjacent degree-two vertices removed from nine.
            // Their partners are among the first seven.
            for(int i=0;i<7;i++) for(int j=0;j<i;j++) {
                int t=(1<<i)|(1<<j);
                if(n==8 && t<skip[7]) continue;
                bool ok=true;
                for(int l : {i,j}) {
                    int degree=0;
                    for(int h=0;h<n;h++) degree+=h!=l && a[l][h]<0;
                    if(degree>=2) ok=false;
                }
                if(ok) extend(n,t);
            }
            return;
        }
        assert(start==6);
        for(int i=0;i<6;i++) for(int j=0;j<i;j++) {
            int t=(1<<i)|(1<<j);
            if(n==7 && t!=skip[6] && (t<skip[6] || (t&skip[6]))) continue;
            if(n==8 && ((t&(skip[6]|skip[7])) || (skip[6]!=skip[7] && t<skip[7])))
                continue;
            extend(n,t);
        }
    }

    // Add a vertex of degree r in the missing graph, with final
    // maximum degree at most r.
    void choices(int d,int r) {
        int room=0;
        for(int i=0;i<d;i++) {
            int h=0;
            for(int j=0;j<d;j++) h+=i!=j && a[i][j]<0;
            if(h>r) return;
            if(h<r) room|=1<<i;
        }
        for(int m=room;m;m=(m-1)&room)
            if(__builtin_popcount(m)==r) extend(d,m);
    }

    void extend(int d,int omissions) {
        skip[d]=omissions;
        for(int i=0;i<d;i++) if(omissions>>i&1) a[d][i]=a[i][d]=-1;
        append(d,0,0);
    }

    // Complete signs for the omitted contacts, after the other signs.
    void missing(int d,int left) {
        if(!left) {solve(d+1); return;}
        int i=__builtin_ctz(left);
        for(int t=9;t<15;t++) {
            Bits h=~Bits(0);
            for(int l=0;l<d && h;l++) if(!(left>>l&1))
                h&=third[M[l][i]][M[l][d]][t];
            while(h) {
                int z=__builtin_ctz(h);
                h&=h-1;
                put(i,d,32*t+z);
                missing(d,left^(1<<i));
            }
        }
    }

    void append(int d,int i,int next) {
        if(skip[d]>>i&1) {append(d,i+1,next); return;}
        if(i==d) {
            if((start==4 && d<8) || (start==5 && d<7))
                if(!canonical(d)) return;
            missing(d,skip[d]);
            return;
        }
        int width=0;
        for(int j=0;j<d;j++) if(i!=j) width=max(width,a[i][j]+1);
        for(int u=0;u<=min(width,2);u++) for(int v=0;v<=min(next,2);v++) {
            a[i][d]=u; a[d][i]=v;
            if(!good(d,i)) continue;
            int t=3*u+v;
            Bits h=(next==0?root[t]:~Bits(0));
            for(int l=0;l<i && h;l++) if(!(skip[d]>>l&1))
                h&=third[M[l][i]][M[l][d]][t];
            while(h) {
                int z=__builtin_ctz(h);
                h&=h-1;
                put(i,d,32*t+z);
                append(d,i+1,max(next,v+1));
            }
        }
    }

    void report() const {
        cerr<<"Part "<<start<<", seed "<<seed_count;
        for(int i=start;i<=10;i++) cerr<<" "<<entered[i]<<"/"<<passed[i];
        cerr<<" "<<double(clock())/CLOCKS_PER_SEC<<" s\n";
    }

    void run() {
        disjoint_signs();
        if(start==8) {
            // The unique signed arrangement from 057i, using nine.py indices.
            read("-0001.120-11002001-200.2012-20010121-02..0122-1101.220-20112.01-");
            int z[]={0,10,4,121,599,127,212,129,128,42,0,243,43,256,82,43,619,254,
                     254,93,72,161,80,284,479,115,111,241};
            int k=0;
            for(int i=0;i<8;i++) for(int j=i+1;j<8;j++) {
                int t=z[k++];
                put(i,j,t<288?t:t-144);
            }
            solve(8);
        } else {
            set<string> prev={"-"};
            for(int n=2;n<=start;n++) {
                set<string> out;
                for(const string& code:prev) {
                    Pattern x;
                    x.n=n-1; x.decode(code); x.n=n;
                    x.extend(out);
                }
                prev.swap(out);
            }
            assert(prev.size()==(start==4?10:start==5?110:186));
            if(start<6) for(const string& s : prev) {
                read(s);
                int p[5]={0,1,2,3,4};
                do {
                    int k=key(p);
                    if(keys.count(k)) assert(keys[k]==s);
                    keys[k]=s;
                } while(next_permutation(p,p+start));
            }
            for(const string& s : prev) {
                read(s);
                signs();
                if(++seed_count%10==0 || start==4) report();
            }
        }
        report();
        assert(passed[10]==0);
    }
};

int main(int argc,char** argv) {
    assert(argc==2);
    Search s;
    s.start=stoi(argv[1]);
    assert(s.start==4 || s.start==5 || s.start==6 || s.start==8);
    s.run();
}
