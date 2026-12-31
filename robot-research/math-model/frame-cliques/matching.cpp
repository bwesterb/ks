// Signed eight-frame patterns with three independent missing contacts.
// Checks for 057i. The Python stage applies further necessary tests.
#define SEVEN_LIBRARY
#include "seven.cpp"
#include <unordered_map>

constexpr int N=8;
int reversed_sign[480];
Bits third[480][480][15];

void disjoint_signs() {
    prepare();
    forms.resize(288);
    for(int z=0;z<512;z++) {
        Matrix m;
        for(int i=0;i<3;i++) for(int j=0;j<3;j++)
            m.a[i][j]=(z>>(3*i+j)&1)?1:-1;
        bool good=true;
        for(int i=0;i<3;i++) for(int j=0;j<i;j++) {
            int u=0,v=0;
            for(int k=0;k<3;k++) {
                int t=m.a[i][k]*m.a[j][k];
                u=min(u,t); v=max(v,t);
            }
            if(u==0 || v==0) good=false;
        }
        if(good) {
            m.finish();
            assert(abs(m.det)==4);
            forms.push_back(m);
        }
    }
    assert(forms.size()==480);
    for(int i=0;i<480;i++) {
        int t=-1;
        for(int j=0;j<480;j++) {
            bool yes=true;
            for(int u=0;u<3;u++) for(int v=0;v<3;v++)
                if(forms[i].a[u][v]!=forms[j].a[v][u]) yes=false;
            if(yes) {assert(t==-1); t=j;}
        }
        assert(t>=0);
        reversed_sign[i]=t;
    }
    for(int i=0;i<480;i++) for(int j=0;j<480;j++) for(int k=0;k<480;k++)
        if(forms[i].det*forms[j].det*forms[k].det>0 &&
           product(i,k,j) && product(reversed_sign[i],j,k) &&
           product(j,reversed_sign[k],i))
            third[i][j][k/32]|=Bits(1)<<(k%32);
}

#ifndef CONTACT_SIGN_LIBRARY
struct Cost {
    int first,second;
    void add(int *row,int sign) const {
        row[first]+=sign;
        if(second>=0) row[second]+=sign;
    }
};

struct LogCheck {
    // All stored coefficients have absolute value at most cap.
    // 2*cap*cap fits in a signed 32-bit integer.
    static constexpr int D=127;
    static constexpr int cap=16383;
    int pivot[D][D];
    bool used[D]{};
    Cost W[N][N][3][3];

    static bool eliminate(int *x,const int *p,int i,int len) {
        const int a=x[i], b=p[i];
        if(!a) return true;
        assert(abs(b)<=cap && abs(a)<=cap);
        int h=0,large=0;
        for(int k=0;k<len;k++) {
            x[k]=b*x[k]-a*p[k];
            large=max(large,abs(x[k]));
        }
        if(large>cap) {
            for(int k=0;k<len && h!=1;k++) h=gcd(h,x[k]);
            if(large/h>cap) return false;
            for(int k=0;k<len;k++) x[k]/=h;
        }
        return true;
    }

    static bool contradiction(const int *x,int len) {
        int u=0,v=0;
        for(int k=0;k<len;k++) {
            u=min(u,x[k]); v=max(v,x[k]);
        }
        return (u<0)!=(v>0);
    }

    bool insert(int *x) {
        for(int i=D-1;i>=0;i--) if(x[i]) {
            if(!used[i]) {
                if(contradiction(x,i+1)) return false;
                used[i]=true;
                copy(x,x+D,pivot[i]);
                return true;
            }
            // Drop this equation if it exceeds the coefficient cap.
            if(!eliminate(x,pivot[i],i,i+1)) return true;
        }
        return true;
    }

    bool finish() {
        for(int i=0;i<D;i++) if(used[i]) {
            int *x=pivot[i];
            for(int j=0;j<i;j++) if(used[j])
                // At the cap, pass this case to the Python stage.
                if(!eliminate(x,pivot[j],j,i+1)) return true;
            if(contradiction(x,i+1)) return false;
        }
        return true;
    }

    bool triple(int a,int b,int c) {
        auto &L=W[a][b],&R=W[b][c],&T=W[a][c];
        for(int i=0;i<3;i++) for(int j=0;j<3;j++) {
            int count=(T[i][j].first>=0);
            for(int k=0;k<3;k++)
                count+=L[i][k].first>=0 && R[k][j].first>=0;
            if(count!=2) continue;
            int row[D]{};
            int sign=1;
            if(T[i][j].first>=0) {T[i][j].add(row,sign); sign=-sign;}
            for(int k=0;k<3;k++) if(L[i][k].first>=0 && R[k][j].first>=0) {
                L[i][k].add(row,sign);
                R[k][j].add(row,sign);
                sign=-sign;
            }
            if(!insert(row)) return false;
        }
        return true;
    }

    bool pass(const int (&slot)[N][N]) {
        int d=0;
        for(int a=0;a<N;a++) for(int b=a+1;b<N;b++) {
            int i=slot[a][b],j=slot[b][a];
            auto &R=W[a][b];
            if(i<0) {
                for(int u=0;u<3;u++) for(int v=0;v<3;v++) R[u][v]={d++,-1};
            } else {
                int p[2]={(i+1)%3,(i+2)%3},q[2]={(j+1)%3,(j+2)%3};
                R[i][j]={-1,-1};
                for(int u=0;u<2;u++) {
                    R[p[u]][j]={d+u,-1};
                    R[i][q[u]]={d+2+u,-1};
                    for(int v=0;v<2;v++) R[p[u]][q[v]]={d+1-u,d+3-v};
                }
                d+=4;
            }
            for(int u=0;u<3;u++) for(int v=0;v<3;v++) W[b][a][v][u]=R[u][v];
        }
        assert(d==D);
        fill(used,used+D,false);
        for(int a=0;a<N;a++) for(int b=a+1;b<N;b++) for(int c=b+1;c<N;c++)
            if(!triple(a,b,c) || !triple(a,c,b) || !triple(b,a,c)) return false;
        return finish();
    }
} logs;

unordered_map<int,string> keys;
long long counts[N+1]{},kept=0;

struct Family {
    int a[N][N]{},M[N][N]{},miss[3]{};
    string initial;

    void read(const string& s) {
        initial=s;
        assert(s.size()==25);
        for(int i=0;i<5;i++) for(int j=0;j<5;j++)
            a[i][j]=(i==j?-1:s[i*5+j]-'0');
    }

    // Encode the twenty off-diagonal entries in base three, relabelling
    // each row by first occurrence. The leading digit is always zero.
    int key(const int *p) const {
        int code=0;
        for(int i=0;i<5;i++) {
            int label[3]={-1,-1,-1},next=0;
            for(int j=0;j<5;j++) if(i!=j) {
                int w=a[p[i]][p[j]];
                assert(0<=w && w<3);
                int &v=label[w];
                if(v<0) v=next++;
                code=code*3+v;
            }
        }
        return code;
    }

    void register_permutations() const {
        int p[5]={0,1,2,3,4};
        do {
            int k=key(p);
            if(keys.count(k)) assert(keys[k]==initial);
            keys[k]=initial;
        } while(next_permutation(p,p+5));
    }

    bool canonical(int d) const {
        // Test the other five-base subsets using the new frame d.
        for(int m=0;m<1<<(d-5);m++) {
            int p[5]={0,1,2,3,4};
            for(int i=5;i<d;i++) if(m>>(i-5)&1) p[miss[i-5]]=i;
            p[miss[d-5]]=d;
            auto q=keys.find(key(p));
            if(q==keys.end() || q->second<initial) return false;
        }
        return true;
    }

    void output() const {
        for(int i=0;i<N;i++) for(int j=0;j<N;j++)
            cout<<(i==j?'-':a[i][j]<0?'.':char('0'+a[i][j]));
        for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) {
            int v=M[i][j];
            // Use the sign numbering in 057f for the Python stage.
            cout<<" "<<(v<288?v:v+144);
        }
        cout<<"\n";
    }

    bool good(int d,int i,int omitted) const {
        for(int k=0;k<i;k++) if(k!=omitted) {
            if(a[k][i]>=0 && ((a[i][d]==a[i][k])+(a[k][d]==a[k][i])
                +(a[d][i]==a[d][k])>1)) return false;
            if(a[d][i]!=a[d][k]) continue;
            for(int j=0;j<d;j++)
                if(j!=i && j!=k && a[i][d]==a[i][j] &&
                   a[k][d]==a[k][j] && a[j][i]==a[j][k]) return false;
        }
        return true;
    }

    void put(int i,int j,int k) {
        M[i][j]=k;
        M[j][i]=reversed_sign[k];
    }

    void signs(int i=0,int j=1) {
        if(j==5) {solve(5); return;}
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

    void solve(int d) {
        counts[d]++;
        if(d==N) {
            if(logs.pass(a)) {kept++; output();}
            return;
        }
        // The three missing partners in the original five are increasing.
        for(int i=(d==5?0:miss[d-6]+1);i<=5-(N-d);i++) {
            miss[d-5]=i;
            a[d][i]=a[i][d]=-1;
            append(d,i);
        }
    }

    void append(int d,int omitted,int i=0,int next=0) {
        if(i==omitted) {append(d,omitted,i+1,next); return;}
        if(i==d) {
            if(!canonical(d)) return;
            // Last pair in this column, the unique missing contact.
            for(int t=9;t<15;t++) {
                Bits h=~Bits(0);
                for(int l=0;l<i && h;l++) if(l!=omitted)
                    h&=third[M[l][omitted]][M[l][d]][t];
                while(h) {
                    int z=__builtin_ctz(h);
                    h&=h-1;
                    put(omitted,d,32*t+z);
                    solve(d+1);
                }
            }
            return;
        }
        int width=0;
        for(int j=0;j<d;j++) if(i!=j) width=max(width,a[i][j]+1);
        for(int u=0;u<=min(width,2);u++) for(int v=0;v<=min(next,2);v++) {
            a[i][d]=u; a[d][i]=v;
            if(!good(d,i,omitted)) continue;
            int t=3*u+v;
            Bits h=(next==0?root[t]:~Bits(0));
            for(int l=0;l<i && h;l++) if(l!=omitted)
                h&=third[M[l][i]][M[l][d]][t];
            while(h) {
                int z=__builtin_ctz(h);
                h&=h-1;
                put(i,d,32*t+z);
                append(d,omitted,i+1,max(next,v+1));
            }
        }
    }
};

int main() {
    // First generate the five-base inputs exactly as in 057e.
    disjoint_signs();
    set<string> prev={"-"};
    for(int n=2;n<=5;n++) {
        set<string> out;
        for(const string& code:prev) {
            Pattern x;
            x.n=n-1; x.decode(code); x.n=n;
            x.extend(out);
        }
        prev.swap(out);
    }
    assert(prev.size()==110);
    Family p;
    for(const string& s:prev) {
        p.read(s);
        p.register_permutations();
    }
    for(const string& s:prev) {
        p.read(s);
        p.signs();
    }
    const int expected[N+1]={0,0,0,0,0,234,14289,162825,176417};
    for(int i=5;i<=N;i++) {
        cerr<<i<<" bases, signed patterns "<<counts[i]<<'\n';
        assert(counts[i]==expected[i]);
    }
    cerr<<"Passed to Python "<<kept<<'\n';
    assert(kept==2282);
}
#endif
