// Verify the two seven-base contact restrictions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
using namespace std;

using Bits = uint32_t;
struct Matrix {
    int a[3][3]{};
    int det = 0;
    void finish() {
        for(int i=0;i<3;i++) {
            int j=(i+1)%3,k=(i+2)%3;
            det += a[0][i]*(a[1][j]*a[2][k]-a[1][k]*a[2][j]);
        }
        assert(det);
    }
};
vector<Matrix> forms;
int transpose_id[432];
Bits root[9],allowed[288][288][9];

// Every scalar equation of the matrix product needs either both signs
// or only zero terms. Its right side is moved to the left.
bool product(int l,int r,int t) {
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) {
        int u=-forms[t].a[i][j],v=u;
        for(int k=0;k<3;k++) {
            int x=forms[l].a[i][k]*forms[r].a[k][j];
            u=min(u,x); v=max(v,x);
        }
        if((u<0)!=(v>0)) return false;
    }
    return true;
}

bool triangle(int ab,int ac,int bc) {
    return forms[ab].det*forms[ac].det*forms[bc].det>0 &&
           product(ab,bc,ac) &&
           product(transpose_id[ab],ac,bc) &&
           product(ac,transpose_id[bc],ab);
}

void prepare() {
    const int base[3][3]={{0,1,1},{1,1,-1},{1,-1,1}};
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) for(int z=0;z<32;z++) {
        Matrix m;
        for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
            int a=u==0?i:u==i?0:u;
            int b=v==0?j:v==j?0:v;
            m.a[u][v]=(1-2*(((z>>u)^(z>>(3+v)))&1))*base[a][b];
        }
        m.finish(); forms.push_back(m);
        bool good=true;
        for(int v=0;v<3;v++) {
            int u=0;
            while(!m.a[u][v]) u++;
            if(m.a[u][v]<0) good=false;
        }
        if(good) root[3*i+j]|=Bits(1)<<z;
    }
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) for(int z=0;z<16;z++) {
        Matrix m;
        m.a[i][j]=(z&1)?1:-1;
        int w=-1,k=1;
        for(int a=0;a<3;a++) for(int b=0;b<3;b++) if(i!=a&&j!=b) {
            int x=k==4?w:((z>>k&1)?1:-1);
            m.a[a][b]=x;
            w*=x; k++;
        }
        m.finish(); forms.push_back(m);
    }
    assert(forms.size()==432);
    for(int i=0;i<432;i++) {
        int t=-1;
        for(int j=0;j<432;j++) {
            bool yes=true;
            for(int u=0;u<3;u++) for(int v=0;v<3;v++)
                if(forms[i].a[u][v]!=forms[j].a[v][u]) yes=false;
            if(yes) {assert(t==-1); t=j;}
        }
        assert(t>=0); transpose_id[i]=t;
    }
    for(int i=0;i<288;i++) for(int j=0;j<288;j++) for(int k=0;k<288;k++)
        if(triangle(i,j,k)) allowed[i][j][k/32]|=Bits(1)<<(k%32);
}

struct Pattern {
    int n=1,slot[7][7]{},mat[7][7]{};
    bool sharing=false;

    int type(int i,int j) const {
        assert(0<=i && i<j && j<7 && j<n && n<=7);
        return 3*slot[i][j]+slot[j][i];
    }

    void decode(const string& s) {
        assert(int(s.size())==n*n);
        for(int i=0;i<n;i++) for(int j=0;j<n;j++)
            if(i!=j) slot[i][j]=s[n*i+j]-'0';
    }

    // Row labels are numbered by first use. When present, the sharing
    // pair remains last and its common slot enters both rows.
    string canonical() const {
        int p[7];
        iota(p,p+n,0);
        string best(n*n,'9');
        int end=sharing?n-2:n;
        do {
            for(int sw=0;sw<=int(sharing);sw++) {
                if(sw) swap(p[n-2],p[n-1]);
                string s(n*n,'-');
                int cmp=0;
                for(int i=0;i<n && cmp<=0;i++) {
                    int label[3]={-1,-1,-1},top=0;
                    for(int j=0;j<n;j++) if(i!=j) {
                        int& v=label[slot[p[i]][p[j]]];
                        if(v<0) v=top++;
                        s[i*n+j]=char('0'+v);
                        if(!cmp) cmp=s[i*n+j]-best[i*n+j];
                        if(cmp>0) break;
                    }
                }
                if(cmp<0) best=s;
                if(sw) swap(p[n-2],p[n-1]);
            }
        } while(next_permutation(p,p+end));
        return best;
    }

    // Sign matrices for 01, 02, 12, 03, 13, 23, etc.
    bool signs(int i=0,int j=1) {
        if(j==n) return true;
        assert(0<=i && i<j && j<7 && j<n && n<=7);
        if(sharing && i==n-2 && j==n-1) {
            int start=288+16*type(i,j);
            for(int k=start;k<start+16;k++) {
                bool ok=true;
                for(int l=0;l<i && ok;l++) ok=triangle(mat[l][i],mat[l][j],k);
                if(ok) {
                    mat[i][j]=k;
                    return true;
                }
            }
            return false;
        }
        Bits mask=i==0?root[type(i,j)]:~Bits(0);
        for(int k=0;k<i;k++) mask&=allowed[mat[k][i]][mat[k][j]][type(i,j)];
        while(mask) {
            int b=__builtin_ctz(mask);
            mask&=mask-1;
            mat[i][j]=32*type(i,j)+b;
            bool ok=true;
            for(int k=i+1;k<j && ok;k++) {
                if(sharing && j==n-1 && k==n-2) continue;
                Bits h=~Bits(0);
                for(int l=0;l<=i;l++) h&=allowed[mat[l][k]][mat[l][j]][type(k,j)];
                ok=h!=0;
            }
            if(!ok) continue;
            if(i+1==j?signs(0,j+1):signs(i+1,j)) return true;
        }
        return false;
    }

    bool same(int i,int j,int k) const {return slot[i][j]==slot[i][k];}
    // Check triangles and squares in the disjoint subfamily up through
    // the new edge (d,i). If d shares with 'end', omit 'end' here.
    bool good(int d,int i,int end) const {
        for(int k=0;k<i;k++) {
            if(same(d,i,k)+same(i,d,k)+same(k,d,i)>1) return false;
            if(!same(d,i,k)) continue;
            for(int j=0;j<end;j++)
                if(j!=i && j!=k && same(i,d,j) && same(j,i,k) && same(k,j,d))
                    return false;
        }
        return true;
    }

    void extend(set<string>& out,int i=0,int next=0) {
        int d=n-1,end=d-int(sharing);
        if(i==end) {
            if(signs()) out.insert(canonical());
            return;
        }
        int limit=0;
        for(int j=0;j<d;j++) if(i!=j) limit=max(limit,slot[i][j]+1);
        for(int a=0;a<=min(limit,2);a++) for(int b=0;b<=min(next,2);b++) {
            if(sharing) {
                bool duplicate=slot[end][i]==slot[end][d];
                if(duplicate!=(a==slot[i][end]) || duplicate!=(b==0)) continue;
            }
            slot[i][d]=a; slot[d][i]=b;
            if(good(d,i,end)) extend(out,i+1,max(next,b+1));
        }
    }
};

#ifndef SEVEN_LIBRARY
int main() {
    prepare();
    set<string> prev={"-"};
    for(int n=2;n<=7;n++) {
        for(int s=0;s<=(n==7);s++) {
            set<string> out;
            for(const string& code:prev) {
                Pattern x;
                x.n=n-1; x.decode(code); x.n=n;
                if(!s) x.extend(out);
                else for(int i=0;i<6;i++) for(int v=0;v<3;v++) {
                    Pattern y=x;
                    y.sharing=true;
                    for(int j=0;j<6;j++) swap(y.slot[i][j],y.slot[5][j]);
                    for(int j=0;j<6;j++) swap(y.slot[j][i],y.slot[j][5]);
                    y.slot[5][6]=v;
                    y.slot[6][5]=0;
                    y.extend(out,0,1);
                }
            }
            cerr<<"n="<<n<<" sharing="<<s<<" patterns="<<out.size()<<'\n';
            const int expected[8]={0,1,1,2,10,110,186,5};
            assert(int(out.size())==(s?39:expected[n]));
            if(n<7) prev=out;
            else for(const string& code:out) {
                Pattern x;
                x.n=7; x.sharing=s; x.decode(code);
                assert(x.canonical()==code && x.signs());
                cout<<(s?'S':'D')<<" "<<code<<"\n";
            }
        }
    }
}
#endif
