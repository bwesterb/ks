// 056bp32. Extend a complete six by one basis missing a partner,
// then append bases each missing exactly two old positions.
// Argument 6, 7 or 8 is the number of input bases.
// Suffix d allows duplicate witnesses of a contact.
constexpr int N=6;
#include "replacement_sources.hpp"
#include "../squared_intervals.hpp"

bool repeated=false;
struct Seven : Engine{
    long long kept=0;
    void record(Alt& r)override{
        for(int z:r.last){
            bool ok=true;
            if(!repeated&&z<432){
                int h=(z-288)/48;
                for(int i=0;i<6;i++)if(i!=r.x&&f.slot[r.x][i]==h)ok=false;
            }
            if(!ok)continue;
            ++kept;
            for(int i=0;i<6;i++)for(int j=i+1;j<7;j++)
                cout<<(j<6?f.mat[i][j]:i==r.x?z:r.m[i])<<' ';
            cout<<'\n';
        }
    }
    void join(const Alt&,const Alt&,int,int,int,int,int)override{}
};

// Precompute transition sign compatibility, now including triangles
// with more than one exceptional matrix. Store possibilities for the
// last transition in separate arrays for ordinary and exceptional.
int T[624];
bool tri(int ab,int ac,int bc){
    return (ab>=432||ac>=432||bc>=432||forms[ab].det*forms[ac].det*forms[bc].det>0)
        && product(ab,bc,ac)&&product(T[ab],ac,bc)&&product(ac,T[bc],ab);
}
Bits comp[624][288][9];
using Mask=array<uint64_t,6>;
Mask pass[624][288];
void init(){
    prepare_full();
    for(int i=0;i<432;i++)T[i]=transpose_id[i];
    for(int i=432;i<624;i++){
        T[i]=-1;
        for(int j=432;j<624;j++){
            bool z=true;
            for(int u=0;u<3;u++)for(int v=0;v<3;v++)if(forms[i].a[u][v]!=forms[j].a[v][u])z=false;
            if(z)T[i]=j;
        }
        assert(T[i]>=432);
    }
    for(int i=0;i<624;i++)for(int j=0;j<288;j++)for(int k=0;k<624;k++)if(tri(i,j,k)){
        if(k<288)comp[i][j][k/32]|=1u<<(k%32);
        else pass[i][j][(k-288)/64]|=1ULL<<((k-288)%64);
    }
}
long long visits[10]{},hits=0,all=0,nz=0,kept=0;
LogFilter<9> test;

template<int H>struct Extend{
    int m[H][H]{},t[H],w[H],a,b;
    int id[3*H];
    unsigned g[3*H]{},active;
    void link(int i,int j){g[id[i]]|=1u<<id[j];g[id[j]]|=1u<<id[i];}
    bool read(const string& s){
        istringstream row(s);
        iota(id,id+3*H,0);
        int gaps=0;
        for(int i=0;i<H;i++)for(int j=i+1;j<H;j++){
            int z;
            assert(row>>z);
            assert(0<=z&&z<624);
            m[i][j]=test.sign[i][j]=z;m[j][i]=T[z];
            gaps+=z>=288;
            if(288<=z&&z<432){
                int x=id[3*i+(z-288)/48],y=id[3*j+(z-288)/16%3];
                for(int& h:id)if(h==y)h=x;
            }
        }
        assert(gaps==(H==7?1:3));
        for(int i=0;i<H;i++){
            for(int u=0;u<3;u++)link(3*i+u,3*i+(u+1)%3);
            for(int j=i+1;j<H;j++)if(m[i][j]<288){
                int z=m[i][j]/32;
                link(3*i+z/3,3*j+z%3);
            }
        }
        for(int i=0;i<3*H;i++){
            if(g[i]>>i&1)return false;
            for(int j=0;j<i;j++)if(__builtin_popcount(g[i]&g[j])>1)return false;
        }
        static cosine::Test old;
        return !old.refuted(3*H,g,1);
    }
    void finish(){
        int h[2][336];
        int z[2]{};
        for(int u=0;u<2;u++){
            int x=u?b:a;
            Mask q=pass[m[w[0]][x]][t[w[0]]];
            for(int k=1;k<H-2;k++){
                const auto& d=pass[m[w[k]][x]][t[w[k]]];
                for(int l=0;l<6;l++)q[l]&=d[l];
            }
            for(int l=0;l<6;l++)while(q[l]){
                int f=288+64*l+__builtin_ctzll(q[l]);q[l]&=q[l]-1;
                if(f<432){
                    bool good=true;
                    for(int k=0;k<H-2;k++){
                        int i=w[k],c=m[i][x];
                        // Both partners contacting i use their common
                        // ray exactly when the targets in i agree.
                        if(c>=288)continue;
                        bool same=c/96==t[i]/96;
                        if((!repeated&&same)||same!=(c/32%3==(f-288)/48)
                            ||same!=(t[i]/32%3==(f-288)/16%3))good=false;
                    }
                    if(!good)continue;
                }
                h[u][z[u]++]=f;
            }
            if(!z[u])return;
        }
        ++hits;
        for(int i=0;i<z[0];i++)for(int j=0;j<z[1];j++)if(tri(m[a][b],h[0][i],h[1][j])){
            t[a]=h[0][i];t[b]=h[1][j];++all;
            for(int u=0;u<H;u++)test.sign[u][H]=t[u];
            if(!test.valid(H+1))continue;
            ++nz;
            for(int u=0;u<H+1;u++)for(int v=u+1;v<H+1;v++)cout<<test.sign[u][v]<<' ';
            cout<<'\n';
        }
    }
    void go(int depth,int limit){
        ++visits[depth];
        if(depth==H-2){finish();return;}
        int x=w[depth];
        for(int s=0;s<3;s++)for(int r=0;r<=min(2,limit);r++){
            int k=s*3+r,p=id[3*x+s];
            Bits h=depth?~Bits(0):root[k];
            for(int i=0;i<depth&&h;i++){
                int y=w[i],q=id[3*y+t[y]/96];
                // p and q are old targets outside the new basis. A
                // common normal in a contacting old basis cannot be a
                // new slot. Distinct slots cannot hit adjacent targets.
                bool same=r==t[y]/32%3;
                if(p==q?(!repeated||!same):(same?bool(g[p]&g[q]&active):bool(g[p]>>q&1)))h=0;
                else h&=comp[m[y][x]][t[y]][k];
            }
            while(h){
                t[x]=k*32+__builtin_ctz(h);h&=h-1;
                go(depth+1,max(limit,r+1));
            }
        }
    }
    void run(){
        int d[H]{};
        for(int i=0;i<H;i++)for(int j=i+1;j<H;j++)
            if(m[i][j]>=288){++d[i];++d[j];}
        // With seven input bases we require contact to the last.
        int cap=H==7?6:H;
        for(a=0;a<cap;a++)if(d[a]<2)for(b=a+1;b<cap;b++)if(d[b]<2){
            int k=0;active=0;
            for(int i=0;i<H;i++)if(i!=a&&i!=b){
                w[k++]=i;
                for(int j=0;j<3;j++)active|=1u<<id[3*i+j];
            }
            go(0,0);
        }
    }
};
template<int H>void apply(){
    init();
    string s;int cnt=0;
    while(getline(cin,s)){
        ++cnt;
        Extend<H> e;
        if(!e.read(s))continue;
        ++kept;
        e.run();
    }
    cerr<<"sources "<<cnt<<" kept "<<kept<<" visits ";
    for(int i=0;i<=H-2;i++)cerr<<visits[i]<<' ';
    cerr<<"pairs "<<hits<<" tests "<<all<<" kept "<<nz<<'\n';
}
int main(int argc,char** argv){
    assert(argc==2);
    string s=argv[1];
    if(s.size()==2&&s.back()=='d'){repeated=true;s.pop_back();}
    if(s=="6"){
        Seven e;run(e);cerr<<e.kept<<" kept\n";
    }else if(s=="7")apply<7>();
    else if(s=="8")apply<8>();
    else return 1;
    return 0;
}
