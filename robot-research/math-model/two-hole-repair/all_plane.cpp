// 107o. Octant assignments after choosing the graph of bases and its matching.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
using namespace std;

constexpr int N=NN, T=NT;
static_assert((N==29&&T==13)||(N==30&&(T==12||T==13)));
// Bits of edge[a] are the two interior octants of a side of type a.
constexpr int edge[]={3,5,9,6,10,12};
constexpr int label[]={1,2,3,3,2,1};
unsigned choices[64];
long long inputs[16],nodes[16],records[16];
bool stream;
int s,q,full,links;
int old[16],d[16],colour[16];
struct Row {int centre,a,b;};
Row rows[16];
int contact[16][2],nr;
int endpoints[16][2],octant[30],sig[30];

void emit(){
    int n=N-3-s-q;
    int actual=links;
    for(int i=0;i<links;i++){
        auto [x,y]=endpoints[i];
        int a=edge[colour[x]]&edge[colour[y]];
        assert(popcount(unsigned(a))==1);
        octant[i]=countr_zero(unsigned(a));
    }
    records[s]++;
    if(!stream)return;
    int B[T][3]{},r=0;
    for(int i=0;i<nr;i++){
        auto [e,a,b]=rows[i];
        int remain=edge[colour[e]];
        if(a>=0)remain-=1<<octant[a];
        if(b>=0)remain-=1<<octant[b];
        auto fill=[&](int& x){
            if(x>=0)return;
            assert(remain);
            octant[x=actual++]=countr_zero(unsigned(remain));
            remain&=remain-1;
        };
        fill(a);
        fill(b);
        assert(remain==0);
        B[r][0]=n+e;
        B[r][1]=a;
        B[r++][2]=b;
    }
    int mate=n+s;
    for(int i=0;i<s;i++){
        int t=colour[i];
        sig[n+i]=label[t]*(t<3?1:-1);
        if(old[i]){
            B[r][0]=n+i;
            B[r][1]=mate;
            B[r++][2]=N-4+label[t];
            sig[mate++]=-sig[n+i];
        }
    }
    assert(actual==n&&r==T-1&&mate==N-3);
    B[T-1][0]=N-3;
    B[T-1][1]=N-2;
    B[T-1][2]=N-1;
    cout<<N<<" 8 "<<n<<" "<<N-3<<" ";
    for(int i=0;i<n;i++)cout<<octant[i];
    for(int i=n;i<N-3;i++)cout<<" "<<sig[i];
    cout<<" 1 2 3";
    for(auto& row:B)for(int h:row)cout<<" "<<h;
    cout<<'\n';
}

// used and covered index the six types, wings and doubles the three planes.
void rec(int i,int used,int covered,int wings,int doubles){
    nodes[s]++;
    if(6-popcount(unsigned(covered))>s-i)return;
    if(i==s){
        emit();
        return;
    }
    for(unsigned mask=choices[used];mask;mask&=mask-1){
        int a=countr_zero(mask),L=1<<label[a];
        if(old[i]&&(wings&L))continue;
        int nw=wings|(old[i]?L:0);
        int nd=doubles|(!old[i]&&d[i]==2?L:0);
        if((T==12||(T==13&&N==29&&!full))&&(nw&nd))continue;
        colour[i]=a;
        bool ok=true;
        // Test the newly determined common octants. Two shared slots
        // in one side must occupy opposite ends of its edge.
        for(int j=0;j<nr;j++){
            auto [e,x,y]=rows[j];
            if(e>i||x<0)continue;
            for(int t=0;t<2;t++){
                int k=contact[j][t];
                if(k<0||k>i||max(k,e)<i)continue;
                int hit=edge[colour[e]]&edge[colour[k]];
                if(popcount(unsigned(hit))!=1)ok=false;
                int l=contact[j][1-t];
                if(l>=0&&l<=i&&(hit&edge[colour[l]]))ok=false;
            }
        }
        if(ok)rec(i+1,used|(1<<a),covered|((d[i]>old[i])<<a),nw,nd);
    }
}

int main(int argc,char**){
    stream=argc>=2;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    for(int u=0;u<64;u++){
        choices[u]=63;
        int p[]={0,1,2,3};
        do{
            int m[6]{};
            bool fixed=true;
            for(int i=0;i<6;i++){
                int a=0;
                for(int k=0;k<4;k++)if(edge[i]&(1<<k))a|=1<<p[k];
                m[i]=find(edge,edge+6,a)-edge;
                if((u>>i&1)&&m[i]!=i)fixed=false;
            }
            if(fixed)for(int i=0;i<6;i++)if(m[i]<i)choices[u]&=~(1u<<i);
        }while(next_permutation(p,p+4));
    }
    while(cin>>s>>q>>full>>links){
        inputs[s]++;
        int seen[16]{};
        nr=0;
        for(int i=0;i<s;i++){
            cin>>d[i]>>old[i];
            for(int j=old[i];j<d[i];j++){
                int x,y;
                cin>>x>>y;
                rows[nr++]={i,x,y};
                for(int k:{x,y})if(k>=0){
                    assert(k<links&&seen[k]<2);
                    endpoints[k][seen[k]++]=i;
                }
            }
        }
        assert(cin&&nr==T-1-q);
        for(int i=0;i<links;i++)assert(seen[i]==2);
        for(int j=0;j<nr;j++){
            auto [e,x,y]=rows[j];
            auto other=[&](int k){
                return k<0?-1:endpoints[k][0]+endpoints[k][1]-e;
            };
            contact[j][0]=other(x);
            contact[j][1]=other(y);
        }
        rec(0,0,0,0,0);
    }
    assert(cin.eof()&&cout.good());
    for(int i=7;i<T;i++)if(inputs[i])
        cerr<<i<<" words "<<inputs[i]<<" nodes "<<nodes[i]<<" records "<<records[i]<<endl;
}
