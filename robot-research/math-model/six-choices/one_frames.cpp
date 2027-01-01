// 097d. Repeated interior slots and initial incidence constraints.
#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>
#include <array>
#include <bit>
#include <vector>
#include <cassert>
using namespace std;
using M=unsigned;
using S=uint64_t;
M bit(int i){return 1u<<i;}
int low(M x){return countr_zero(x);}
int wt(M x){return popcount(x);}
constexpr int U[]={0,0,0,1,1,2};
constexpr int V[]={1,2,3,2,3,3};
int label(int c){return U[c]^V[c];}
int signid(int c){return U[c] ? -label(c) : label(c);}
constexpr int T=NT,L=NT-1;
struct Choice {M rows;int h;S slots;};
long long frames[31]{},raw,visits;
bool stream;
struct Form {
    int freq[5]{},b[5]{},old[5]{},linked[5]{},lab[6]{},rowlab[L]{},q=0,free=0;
    int group[L]{},type[L]{},oldrow[5]{},first[L][4]{};
    int side[4]{},count[4]{},axes[4]{};
    M words[L]{},adj[T]{};
    int R,N0,n0=1,used[10];
    vector<Choice> choices;
    vector<vector<int>> images;
    void pair(int x,int y){adj[x]|=bit(y);adj[y]|=bit(x);}
    // Rows 0..R-1 avoid F. Old pairs follow them, then F.
    // The noncentral interior slots use bits 4*row + octant.
    void input(){
        for(int i=0;i<5;i++){
            cin>>b[i]>>old[i]>>linked[i]>>freq[i];
            int a=lab[i]=label(b[i]);
            count[a]++;
            if(old[i]){
                int t=oldrow[i]=R+q++;
                pair(t,L);axes[a]++;
                for(int j=0;j<i;j++)if(lab[j]==a&&old[j])pair(t,oldrow[j]);
            }
        }
        assert(R+q==L);
        for(int i=0;i<R;i++){
            string w;
            cin>>group[i]>>type[i]>>w;
            n0+=w.size();
            int a=rowlab[i]=group[i]<5?lab[group[i]]:type[i];
            side[a]++;
            for(char h:w){words[i]|=bit(h-'0');first[i][h-'0']=i;}
            for(int j=0;j<i;j++)if(group[j]==group[i])pair(i,j);
            if(group[i]<5){
                int c=group[i];
                if(old[c])pair(i,oldrow[c]);
            }else if(type[i]){
                int k=0;
                for(int j=0;j<5;j++)if(linked[j]&&lab[j]==a){pair(i,oldrow[j]);k++;}
                free+=!k;
            }
        }
        N0=n0+8+q+free;
        int idx[1<<L][4]{};
        for(M v=1;v<bit(R);v++)if(wt(v)>=2&&wt(v)<=T-10){
            M common=15,labels=0;
            for(M t=v;t;t&=t-1){
                int i=low(t);common&=words[i];
                int a=rowlab[i];
                if(a&&labels&bit(a))common=0;
                labels|=bit(a);
            }
            for(;common;common&=common-1){
                int h=low(common);
                S slots=0;
                for(M t=v;t;t&=t-1)slots|=1ull<<(4*low(t)+h);
                choices.push_back({v,h,slots});
                idx[v][h]=choices.size();
            }
        }
        int k;cin>>k;
        for(int i=0;i<k;i++){
            int p[4],f[L];
            for(int& h:p)cin>>h;
            for(int j=0;j<R;j++)cin>>f[j];
            if(i==0)continue;
            vector<int> image;
            for(auto& c:choices){
                M v=0;
                for(M t=c.rows;t;t&=t-1)v|=bit(f[low(t)]);
                int j=idx[v][p[c.h]];
                assert(j);image.push_back(j-1);
            }
            images.push_back(image);
        }
        assert(cin&&k>0);
    }
    // Keep an increasing prefix of blocks only if minimal under
    // all row and octant transformations sent by one_interior.py.
    bool canonical(int len){
        for(const auto& image:images){
            int list[10];
            for(int i=0;i<len;i++){
                int j=i,t=image[used[i]];
                while(j>0&&list[j-1]>t){list[j]=list[j-1];j--;}
                list[j]=t;
            }
            if(lexicographical_compare(list,list+len,used,used+len))return false;
        }
        return true;
    }
    void repeat(int start,int p,int len,S occupied){
        visits++;
        if(N0-p<=30)emit(N0-p,n0-p);
        if(n0-p<=15||N0-p<=26)return;
        for(int i=start;i<int(choices.size());i++){
            auto [v,h,bits]=choices[i];
            int k=wt(v)-1;
            if((bits&occupied)||n0-p-k<15||N0-p-k<26)continue;
            bool ok=true;
            for(M a=v;a;a&=a-1)for(M b=a&(a-1);b;b&=b-1){
                int x=low(a),y=low(b);
                if((adj[x]&bit(y))||(adj[x]&adj[y]))ok=false;
                for(M t=adj[x];t;t&=t-1)if(adj[low(t)]&adj[y])ok=false;
            }
            if(!ok)continue;
            assert(len<10);used[len]=i;
            if(!canonical(len+1))continue;
            for(M a=v;a;a&=a-1){
                int j=low(a);first[j][h]=low(v);adj[j]|=v^bit(j);
            }
            repeat(i+1,p+k,len+1,occupied|bits);
            for(M a=v;a;a&=a-1){
                int j=low(a);first[j][h]=j;adj[j]^=v^bit(j);
            }
        }
    }
    // Ray 0 is D. Other interiors have indices 1..n-1. The
    // five blockers come next, then other normals, then axes.
    void emit(int N,int n){
        raw++;
        int ax=N-3;
        int B[T][3]{},colour[30]{},sig[30]{},loc[L][4]{},link[4]{};
        int m=1,extra=n+5;
        B[L][0]=ax;B[L][1]=ax+1;B[L][2]=ax+2;
        for(int i=0;i<5;i++){
            sig[n+i]=signid(b[i]);
            if(old[i]){
                int* f=B[oldrow[i]];
                f[0]=ax+lab[i]-1;f[1]=n+i;f[2]=extra;
                sig[extra]=-sig[n+i];
                if(linked[i]){assert(sig[extra]>0);link[lab[i]]=extra;}
                extra++;
            }
        }
        for(int i=0;i<R;i++){
            int k=0;
            B[i][k++]=(group[i]<5?n+group[i]:0);
            for(M t=words[i];t;t&=t-1){
                int h=low(t),&x=loc[first[i][h]][h];
                if(!x){x=m++;colour[x]=h;}
                B[i][k++]=x;
            }
            if(type[i]){
                int y=link[type[i]];
                if(!y){y=extra++;sig[y]=type[i];}
                B[i][k++]=y;
            }
            assert(k==3);
        }
        assert(m==n&&extra==ax);
        M g[30]{},forced[30]{};
        int r[30]{},deg[30]{},need[30]{},cap[30]{};
        for(auto& f:B)for(int j=0;j<3;j++){
            int x=f[j],y=f[(j+1)%3];r[x]++;
            assert(!(g[x]&bit(y)));
            g[x]|=bit(y);g[y]|=bit(x);
        }
        for(int i=n;i<ax;i++){
            int a=ax+abs(sig[i])-1;
            if(!(g[i]&bit(a))){forced[i]|=bit(a);forced[a]|=bit(i);}
        }
        int tri=0;
        for(int i=0;i<N;i++){
            assert(1<=r[i]&&r[i]<=T-10);
            int k=0,z=0;
            for(M f=g[i];f;f&=f-1){
                k+=r[low(f)]-1;z+=r[low(f)]>1;
            }
            for(M f=forced[i];f;f&=f-1)k+=r[low(f)];
            need[i]=r[i]==1||z<=1;
            if(!z&&r[i]==T-10)need[i]=2;
            if(i>=ax&&wt(forced[i])<need[i])return;
            k+=max(0,need[i]-wt(forced[i]));
            cap[i]=T-6-r[i]-k;
            if(cap[i]<0)return;
            deg[i]=2*r[i]+max(need[i],wt(forced[i]));
            if(r[i]==T-10&&deg[i]>N-21)return;
            g[i]|=forced[i];
            for(int j=0;j<i;j++){
                M a=g[i]&g[j];
                if(a&&(a&(a-1)))return;
                if(g[i]&bit(j)){
                    if(r[i]+r[j]>T-8)return;
                    tri+=bool(a);
                }
            }
        }
        if(tri!=3*T)return;
        for(auto& f:B)if(deg[f[0]]+deg[f[1]]+deg[f[2]]>N-12)return;
        // A sole blocker at an axis needs a side with both
        // leaves blocked by other selected centres.
        auto possible=[&](int i,int c){
            if(g[i]&bit(c))return true;
            if(i>=n||(!c&&!colour[i]))return false;
            if(c&&((colour[i]==0||colour[i]==abs(sig[c]))!=(sig[c]>0)))return false;
            if(g[i]&g[c])return false;
            if(cap[i]+(wt(forced[i])<need[i])<r[c]||cap[c]+(wt(forced[c])<need[c])<r[i])return false;
            for(M t=g[i];t;t&=t-1)if(g[low(t)]&g[c])return false;
            return true;
        };
        for(int i=0;i<5;i++)if(count[lab[i]]==1){
            auto blocked=[&](int a){
                for(int c=0;c<6;c++)if(c!=i&&possible(a,c==5?0:n+c))return true;
                return false;
            };
            bool hit=false;
            for(int j=0;j<R;j++)if(group[j]==i)if(blocked(B[j][1])&&blocked(B[j][2]))hit=true;
            if(!hit)return;
        }
        frames[N]++;
        if(!stream)return;
        cout<<N<<" 8 "<<n<<" "<<ax<<" ";
        for(int i=0;i<n;i++)cout<<colour[i];
        for(int i=n;i<ax;i++)cout<<" "<<sig[i];
        cout<<" 1 2 3";
        for(auto& f:B)for(int j:f)cout<<" "<<j;
        cout<<'\n';
    }
};
int main(int argc,char** argv){
    stream=argc>1;
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Form f;
    int k=0;
    while(cin>>f.R){
        k++;f.input();
        bool ok=true;
        for(int i=1;i<=3;i++)if(f.R-f.side[i]<6)ok=false;
        if(ok)f.repeat(0,0,0,0);
        f=Form{};
    }
    assert(cin.eof()&&cout.good());
    cerr<<"forms "<<k<<" visits "<<visits<<" raw "<<raw;
    for(int n=26;n<=30;n++)cerr<<" n"<<n<<" "<<frames[n];
    cerr<<endl;
}
