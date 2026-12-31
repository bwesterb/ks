// 056bp30, 056bp32. Three or four simultaneous replacements
// of a complete five. Three with no duplicate targets (argument 3)
// yield eight-base sources for further extension. Four allowing
// duplicate targets (argument 4) test the raw pair count J=32.
// Option 3d allows duplicate witnesses in the three-replacement test.
constexpr int N=5;
#include "replacement_sources.hpp"

struct Nine : Engine{
    // One vertex per choice of incoming sign matrices, including
    // the exceptional transition from its partner at position x.
    struct Vertex{
        int x;
        int m[5];
    };
    struct Edge{int target,z,pass=0;};
    int size=4;
    vector<Vertex> vs;
    vector<vector<Edge>> ed;
    long long edges=0,fours=0,ordered=0,first=0,left=0;

    void record(Alt& r)override{
        r.id=vs.size();
        for(int last:r.last){
            Vertex v;v.x=r.x;
            for(int i=0;i<5;i++)v.m[i]=i==r.x?last:r.m[i];
            vs.push_back(v);
        }
    }
    void begin_pairs()override{
        ed.clear();ed.resize(vs.size());
    }
    // Does a complete five have an admissible unsigned slot code?
    bool permitted(const Pattern& g)const{
        Entry e(g,natural());
        auto it=code.find({e.code,e.extension});
        return it!=code.end()&&it->second<=current;
    }
    void join(const Alt& a,const Alt& b,int A,int B,int z,int u,int v)override{
        int x=a.x,y=b.x,t=z/32;
        // For partners sharing a ray, a contact with a third
        // basis uses that ray precisely when the two targets agree.
        auto good=[&](int mat,int oldSlot,int newSlot,bool common){
            if(mat>=432)return true;
            bool used=oldSlot==(mat-288)/48;
            return (allow_duplicates||!used)&&used==(newSlot==(mat-288)/16%3)&&used==common;
        };
        if(!good(u,b.a[x],t/3,t%3==b.b[x])||!good(v,a.a[y],t%3,t/3==a.b[y]))return;
        Pattern g=f;
        for(int i=0;i<5;i++)if(i!=x&&i!=y){
            g.slot[i][x]=a.a[i]; g.slot[x][i]=a.b[i];
            g.slot[i][y]=b.a[i]; g.slot[y][i]=b.b[i];
        }
        g.slot[x][y]=t/3;g.slot[y][x]=t%3;
        if(!permitted(g))return;
        ed[A].push_back({B,z});++edges;
    }

    // Selected replacement vertices and the selected sign matrices
    // between them, in increasing order of replaced position.
    int id[4];
    Edge* arc[4][4];
    bool transversal(int mask)const{
        Pattern g=f;
        for(int i=0;i<4;i++)if(mask>>i&1){
            auto& v=vs[id[i]];int x=v.x;
            for(int y=0;y<5;y++)if(y!=x){
                g.slot[y][x]=v.m[y]/96;g.slot[x][y]=v.m[y]/32%3;
            }
        }
        for(int i=0;i<4;i++)if(mask>>i&1)for(int j=i+1;j<4;j++)if(mask>>j&1){
            int x=vs[id[i]].x,y=vs[id[j]].x,t=arc[i][j]->z/32;
            g.slot[x][y]=t/3;g.slot[y][x]=t%3;
        }
        return permitted(g);
    }

    // Log tests on the source with two or three additions.
    bool pair(int i,int j){
        auto& e=*arc[i][j];
        if(!e.pass){
            for(int l=0;l<5;l++){
                check7.sign[l][5]=vs[id[i]].m[l];
                check7.sign[l][6]=vs[id[j]].m[l];
            }
            check7.sign[5][6]=e.z;
            e.pass=check7.valid(7)?1:-1;
        }
        return e.pass==1;
    }
    bool triple(int i,int j,int k){
        if(!pair(i,j)||!pair(i,k)||!pair(j,k))return false;
        int t[3]={i,j,k};
        for(int u=0;u<5;u++)for(int v=0;v<3;v++)
            check8.sign[u][5+v]=vs[id[t[v]]].m[u];
        check8.sign[5][6]=arc[i][j]->z;
        check8.sign[5][7]=arc[i][k]->z;
        check8.sign[6][7]=arc[j][k]->z;
        return check8.valid(8);
    }
    void check(){
        ++fours;
        if(size==3){
            if(!transversal(7))return;
            ++ordered;
            if(!triple(0,1,2))return;
            ++first;
            for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)cout<<check8.sign[i][j]<<' ';
            cout<<'\n';
            return;
        }
        for(int mask:{7,11,13,14,15})if(!transversal(mask))return;
        ++ordered;
        if(!triple(0,1,2))return;
        ++first;
        if(!triple(0,1,3)||!triple(0,2,3)||!triple(1,2,3))return;
        ++left;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)cout<<f.mat[i][j]<<' ';
        for(int a:id)for(int m:vs[a].m)cout<<m<<' ';
        for(int j=1;j<4;j++)for(int i=0;i<j;i++)cout<<arc[i][j]->z<<' ';
        cout<<'\n';
    }

    // Grow a clique. For a new vertex k choose first the edge
    // from k-1, then the edges from k-2 down through 0.
    void attach(int k,int i){
        if(i<0){grow(k+1);return;}
        auto& row=ed[id[i]];
        auto it=lower_bound(row.begin(),row.end(),id[k],
                            [](const Edge& e,int j){return e.target<j;});
        for(;it!=row.end()&&it->target==id[k];++it){
            bool ok=true;
            for(int j=i+1;j<k;j++)
                if(!triangle(arc[i][j]->z,it->z,arc[j][k]->z))ok=false;
            if(ok){arc[i][k]=&*it;attach(k,i-1);}
        }
    }
    void grow(int k){
        if(k==size){check();return;}
        for(auto& e:ed[id[k-1]])if(vs[e.target].x<=k+5-size){
            id[k]=e.target;arc[k-1][k]=&e;
            attach(k,k-2);
        }
    }
    void finish_pairs()override{
        for(auto& row:ed)
            sort(row.begin(),row.end(),[](auto& a,auto& b){return a.target<b.target;});
        for(int a=0;a<int(vs.size());a++)if(vs[a].x<=5-size){id[0]=a;grow(1);}
        vs.clear();
    }
};
int main(int argc,char** argv){
    Nine e;
    if(argc>1){
        assert(argc==2&&(string(argv[1])=="3"||string(argv[1])=="4"||string(argv[1])=="3d"));
        e.size=argv[1][0]-'0';
        e.allow_duplicates=e.size==4||string(argv[1])=="3d";
    }
    run(e);
    cerr<<"edges "<<e.edges<<" cliques "<<e.fours<<" ordered "<<e.ordered
        <<" first "<<e.first<<" left "<<e.left<<'\n';
    if(argc==1)assert(e.left==0);
}
