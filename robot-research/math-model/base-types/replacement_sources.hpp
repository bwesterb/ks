// 056bp29–30. Start with signed sources from complete_seven.cpp.
// The no-contact matrices and their triangle test are from 057f.
#pragma once
#define SEVEN_LIBRARY
#include "../frame-cliques/seven.cpp"

int full_start;
void prepare_full() {
    prepare();
    full_start = int(forms.size());
    for(int z=0;z<512;z++) {
        Matrix m;
        for(int i=0;i<3;i++) for(int j=0;j<3;j++)
            m.a[i][j]=(z>>(3*i+j)&1)?1:-1;
        // An orthogonal matrix needs both signs in every product of rows.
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
            forms.push_back(m);
        }
    }
    assert(int(forms.size())==full_start+192);
}

bool last_triangle(int ab,int ac,int bc) {
    // BC has all entries nonzero. The three sign tests avoid its transpose.
    return product(ab,bc,ac) &&
           product(transpose_id[ab],ac,bc) &&
           product(bc,transpose_id[ac],transpose_id[ab]);
}

#include <map>
#include <unordered_map>
#include <tuple>
#include <cassert>
#include <sstream>
#include <ctime>
// N is the size of the complete source. W is the size of its face.
// Keys are trits in row order on the face. The extension records
// the W old slots and W new slots used by contacts to the last basis.
static_assert(N==5||N==6);
constexpr int W=N-1;
array<int,N> natural(){
    array<int,N> p{};
    iota(p.begin(),p.end(),0);
    return p;
}
struct Entry {
    int from[W][3]{},v[W]{};
    unsigned code=0;
    int extension=0;
    Entry(const Pattern& f,const array<int,N>& p){
        for(int i=0;i<W;i++){
            int map[3]={-1,-1,-1};
            auto get=[&](int a){
                int& z=map[a];
                if(z==-1){z=v[i]++;from[i][z]=a;}
                return z;
            };
            for(int j=0;j<W;j++)if(j!=i)code=3*code+get(f.slot[p[i]][p[j]]);
            int z=v[i];
            extension=3*extension+get(f.slot[p[i]][p[W]]);
            for(int a=0;a<3;a++)get(a);
            v[i]=z;
        }
        int map[3]={-1,-1,-1},cnt=0;
        for(int j=0;j<W;j++){
            int& z=map[f.slot[p[W]][p[j]]];
            if(z==-1)z=cnt++;
            extension=3*extension+z;
        }
    }
};
unordered_map<unsigned,vector<int>> lib;
// A possible replacement for basis x. The incoming signs are
// m[i] for i != x. The matrix from x may take any value in last.
struct Alt{
    bool square=false;
    int x;
    int a[N]{},b[N]{};
    int m[N]{};
    vector<int> last;int id=0;
};
bool passes(int first,int second,int last){
    return last>=432?last_triangle(first,second,last):triangle(first,second,last);
}
#include "replacement_logs.hpp"
Filter check5;
// The two drivers differ in how they process signed candidates.
// A five-base source is chosen maximal over all transversals, and
// initially duplicate witnesses of a contact are ruled out there.
map<pair<unsigned,int>,string> code;
struct Engine{
    Pattern f;
    vector<Alt> alt[N];
    long long roots=0,tests=0,assign=0,passes1=0,passes2=0,tests2=0,unique1=0;
    string current;
    bool allow_duplicates=N==6;
    virtual void record(Alt&){}
    virtual void begin_pairs(){}
    virtual void join(const Alt&,const Alt&,int,int,int,int,int)=0;
    virtual void finish_pairs(){}
    void index(const string& label){
        array<int,N> p=natural();
        do{
            Entry h(f,p);
            lib[h.code].push_back(h.extension);
            if constexpr(N==5)code[{h.code,h.extension}]=label;
        }while(next_permutation(p.begin(),p.end()));
    }
    // Orient the added basis with the first contacting matrix,
    // then try all consistent signs. A square rules out a missing
    // contact between disjoint bases but may collapse at a shared ray.
    void bind(Alt& r,int i=0,int j=0){
        int x=r.x;
        assert(i<=N&&x<N);
        if(i==x){bind(r,i+1,j);return;}
        if(i==N){
            ++assign;
            r.last.clear();
            auto check=[&](int z){
                for(int l=0;l<N;l++)if(l!=x&&!passes(f.mat[l][x],r.m[l],z))return;
                Filter& test=N==6?check7:check6;
                for(int i=0;i<N;i++)test.sign[i][N]=i==x?z:r.m[i];
                if(!test.valid(N+1))return;
                r.last.push_back(z);
                ++passes1;
            };
            if(!r.square)for(int z=432;z<624;z++)check(z);
            // With a shared ray, a contact to a third basis uses
            // that ray exactly when the two targets there coincide.
            for(int u=0;u<3;u++)for(int v=0;v<3;v++){
                bool ok=true;
                for(int l=0;l<N;l++)if(l!=x){
                    bool used=f.slot[x][l]==u;
                    if(!allow_duplicates&&used)ok=false;
                    if(used!=(r.b[l]==v)||used!=(r.a[l]==f.slot[l][x]))ok=false;
                }
                if(!ok)continue;
                for(int z=288+16*(3*u+v);z<288+16*(3*u+v+1);z++)check(z);
            }
            if(r.last.size()){
                ++unique1;record(r);
                alt[x].push_back(r);
            }
            return;
        }
        int t=3*r.a[i]+r.b[i];
        Bits h=j?~Bits(0):root[t];
        for(int k=0;k<i;k++)if(k!=x)h&=allowed[f.mat[k][i]][r.m[k]][t];
        while(h){
            int z=__builtin_ctz(h);h&=h-1;
            r.m[i]=32*t+z;
            bind(r,i+1,j+1);
        }
    }
    // Put x last. For a row with one slot used on the face,
    // a fresh slot has two possible labels in the old numbering.
    void extend(int x){
        array<int,N> p=natural();swap(p[x],p[W]);
        Entry h(f,p);
        Alt r;r.x=x;
        auto& candidates=lib.at(h.code);
        for(int k:candidates){
            if constexpr(N==5)if(code.at({h.code,k})>current)continue;
            ++roots;
            int two=0;
            for(int i=W-1;i>=0;i--){r.b[p[i]]=k%3;k/=3;}
            int d[W];
            for(int i=W-1;i>=0;i--){
                d[i]=k%3;k/=3;
                assert(d[i]<=h.v[i]&&h.v[i]>=1);
                if(d[i]>=h.v[i]&&h.v[i]==1)two|=1<<i;
            }
            for(int options=two;;options=(options-1)&two){
                bool ok=true;
                for(int i=0;i<W;i++){
                    int u=p[i];
                    r.a[u]=h.from[i][d[i]+(options>>i&1)];
                    if(r.a[u]!=f.slot[u][x])continue;
                    for(int j=0;j<i;j++){
                        int v=p[j];
                        if(r.a[v]==f.slot[v][x]&&f.slot[x][u]==f.slot[x][v]&&r.b[u]==r.b[v])ok=false;
                    }
                }
                r.square=!ok;++tests;bind(r);
                if(!options)break;
            }
        }
    }
    // The two replacements contact each other. N-2 triangles have
    // ordinary contacts only. In each other triangle put the one
    // exceptional matrix last, since its transpose may be unindexed.
    void combine(const Alt& a,const Alt& b){
        int x=a.x,y=b.x;
        ++tests2;
        for(int t=0;t<9;t++){
            Bits h=~Bits(0);
            for(int i=0;i<N;i++)if(i!=x&&i!=y)h&=allowed[a.m[i]][b.m[i]][t];
            while(h){
                int z=32*t+__builtin_ctz(h);h&=h-1;
                int id=a.id;
                for(int u:a.last){
                    int A=id++;
                    if(!passes(transpose_id[b.m[x]],transpose_id[z],u))continue;
                    int jd=b.id;
                    for(int v:b.last){
                        int B=jd++;
                        if(!passes(transpose_id[a.m[y]],z,v))continue;
                        ++passes2;
                        join(a,b,A,B,z,u,v);
                    }
                }
            }
        }
    }
    void solve(){
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
            check5.sign[i][j]=check6.sign[i][j]=check7.sign[i][j]=check8.sign[i][j]=f.mat[i][j];
        if(!(N==5?check5:check6).valid(N))return;
        if constexpr(N==5)current=f.canonical();
        for(int i=0;i<N;i++){alt[i].clear();extend(i);}
        begin_pairs();
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
            for(auto&a:alt[i])for(auto&b:alt[j])combine(a,b);
        finish_pairs();
    }
};
void run(Engine& e){
    prepare_full();
    vector<Pattern> list;
    e.f.n=N;
    string s;
    int codes=0;
    while(getline(cin,s)){
        if(s[0]=='#'){
            ++codes;e.f.decode(s.substr(2));e.index(s.substr(2));
        }else{
            istringstream row(s);
            for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
                int m;assert(row>>m && 0<=m && m<288 && m/32==e.f.type(i,j));
                e.f.mat[i][j]=m;e.f.mat[j][i]=transpose_id[m];
            }
            list.push_back(e.f);
        }
    }
    if(N==6)assert(codes==1341&&list.size()==1469);
    else assert(codes==238&&list.size()==539);
    long long entries=0;
    for(auto&[code,v]:lib){
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
        entries+=v.size();
    }
    cerr<<"map "<<lib.size()<<' '<<entries<<' '<<list.size()<<" t="<<double(clock())/CLOCKS_PER_SEC<<'\n';
    for(auto& f:list){e.f=f;e.solve();}
    for(Filter* v:{&check5,&check6,&check7,&check8})if(v!=&check5||N==5)
        cerr<<v->pass[0]<<' '<<v->pass[1]<<' '<<v->pass[2]<<'\n';
    cerr<<e.roots<<' '<<e.tests<<' '<<e.assign<<' '<<e.passes1<<' '
        <<e.unique1<<' '<<e.tests2<<' '<<e.passes2
        <<" t="<<double(clock())/CLOCKS_PER_SEC<<'\n';
}
