// Three threefold rays in thirteen bases. Use 321, 322 or a missing axis at 320.
#include <cstdint>
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Bits=uint64_t;
int low(Bits x){return countr_zero(x);}
int weight(Bits x){return popcount(x);}
int T,N,AX,K[4],r[4],present;
#ifndef KS_ROWS
#define KS_ROWS 9
#endif
constexpr int R=KS_ROWS;
static_assert(R==9||R==8);
int emitted=0;
long long visits=0;
struct Choice{Bits rows,slots;int c;};
struct Record{
    int s[4]{},p;
    string word[9];
    int tag[9]{},normal[9]{},first[9][4]{};
    unsigned adj[9]{};
    vector<Choice> choices;
    vector<vector<int>> images;
    int previous[10]{};
    long long lines=0;
    int high=2;
    unsigned reserved=0;
    bool input(){
        if(!(cin>>s[1]>>s[2]>>s[3]>>p))return false;
        int idx[512][4]{};
        for(int i=0;i<R;i++)cin>>word[i];
        for(int i=0;i<R;i++)cin>>normal[i];
        for(int i=0;i<R;i++){
            if(word[i].size()==2)tag[i]=(word[i][0]-'0')^(word[i][1]-'0');
            for(char ch:word[i])first[i][ch-'0']=i;
            for(int j=0;j<i;j++)if(tag[i]&&tag[i]==tag[j]&&normal[i]==normal[j]&&word[i]==word[j]){
                adj[i]|=1<<j;adj[j]|=1<<i;
            }
        }
        for(int i=0;i<R;i++)if(tag[i]&&weight(adj[i])+(normal[i]>0)==2){
            reserved|=1u<<i;
            if((adj[i]&((1u<<i)-1))==0)--high;
        }
        // A shared interior specifies its rows and common octant.
        // Two sides in the same plane cannot share one.
        for(unsigned v=1;v<(1u<<R);v++){
            if(weight(v)<2||weight(v)>min(T-10,T-6-r[1]))continue;
            if(weight(v)==3 && (reserved&v))continue;
            unsigned planes=0,common=15;
            for(unsigned q=v;q;q&=q-1){
                int i=low(q);
                if(tag[i]){
                    if(planes & 1u<<tag[i])common=0;
                    planes|=1u<<tag[i];
                }
                unsigned d=0;
                for(char x:word[i])d|=1u<<(x-'0');
                common&=d;
            }
            // Project at each axis. A ray occurs on at most
            // one side per label, so it has at least d-1 untouched
            // occurrences if it occurs on a side, d otherwise.
            for(int i=1;i<=3;i++)
                if(weight(v)>R-3-s[i]+int(bool(planes&(1u<<i))))common=0;
            for(unsigned q=common;q;q&=q-1){
                int h=low(q);Bits z=0;
                for(unsigned t=v;t;t&=t-1)z|=Bits(1)<<(4*low(t)+h);
                choices.push_back({v,z,h});idx[v][h]=choices.size();
            }
        }
        int k;cin>>k;
        int ip[4]{},it[9]{};
        for(int h=0;h<k;h++){
            int f[4],t[9];
            for(int& v:f)cin>>v;
            for(int i=0;i<R;i++)cin>>t[i];
            if(!h){
                for(int i=0;i<4;i++)ip[f[i]]=i;
                for(int i=0;i<R;i++)it[t[i]]=i;
                continue;
            }
            vector<int> row;
            for(auto choice:choices){
                unsigned v=0;
                for(unsigned q=choice.rows;q;q&=q-1)v|=1u<<it[t[low(q)]];
                int x=idx[v][ip[f[choice.c]]];
                assert(x>0);row.push_back(x-1);
            }
            images.push_back(row);
        }
        assert(k>0&&cin);
        return true;
    }
    // Compare the sorted list of identifications with its images.
    // Once a prefix loses, it cannot recover on adding larger choices.
    bool canonical(int len){
        assert(1<=len&&len<=9);
        for(const auto& row:images){
            int sorted[10];
            for(int i=0;i<len;i++){
                int j=i,t=row[previous[i]];
                while(j>0 && sorted[j-1]>t){sorted[j]=sorted[j-1];--j;}
                sorted[j]=t;
            }
            if(lexicographical_compare(sorted,sorted+len,previous,previous+len))return false;
        }
        return true;
    }
    void repeat(int start,int remaining,int len,Bits used,unsigned taken=0){
        visits++;
        if(high<0||remaining<high*2)return;
        if(!remaining){emit();return;}
        for(int k=start;k<(int)choices.size();k++){
            auto [v,z,h]=choices[k];
            int cost=weight(v)-1;
            if((z&used)||cost>remaining)continue;
            if(cost==2){
                if(!high||(v&taken))continue;
            }else if(remaining==high*2)continue;
            // A shorter path between two rows rules out identifying
            // the new interior. A single block may join many rows.
            bool ok=true;
            for(unsigned q=v;q;q&=q-1){
                int i=low(q);
                for(unsigned p=q&(q-1);p;p&=p-1){
                    int j=low(p);
                    if((adj[i]&(1u<<j)) || (adj[i]&adj[j]))ok=false;
                    for(unsigned r=adj[i];r;r&=r-1)if(adj[low(r)]&adj[j])ok=false;
                }
            }
            if(!ok)continue;
            assert(len<9);previous[len]=k;
            if(!canonical(len+1))continue;
            for(unsigned q=v;q;q&=q-1){
                int j=low(q);first[j][h]=low(v);adj[j]|=v^(1u<<j);
            }
            high-=cost==2;
            repeat(k+1,remaining-cost,len+1,used|z,taken|(cost==2?v:0));
            high+=cost==2;
            for(unsigned q=v;q;q&=q-1){
                int j=low(q);first[j][h]=j;adj[j]^=v^(1u<<j);
            }
        }
    }
    void emit(){
        // Interiors first, then old pairs and free normals, then axes.
        int loc[9][4]{},norm[20]{},id[4][4]{},off[4]{},t=0,m=0;
        string colours;
        for(int h=0;h<4;h++)for(int i=0;i<R;i++)
            if(word[i].find(char('0'+h))!=string::npos && first[i][h]==i){
                loc[i][h]=m++;colours.push_back(char('0'+h));
            }
        int B[15][3]={{AX,AX+1,AX+2}};
        int z=present;
        for(int a=1;a<=3;a++){
            off[a]=m+t;
            for(int j=0;j<K[a];j++){
                B[z][0]=AX+a-1;
                B[z][1]=m+t;
                norm[t++]=-a;
                B[z][2]=m+t;
                norm[t++]=a;
                ++z;
            }
        }
        assert(z==T-R);
        unsigned g[30]{},extra[30]{};
        auto pair=[&](int i,int j){extra[i]|=1u<<j;extra[j]|=1u<<i;};
        if(!present)pair(AX,AX+1);
        for(int i=0;i<R;i++){
            int h=0;
            int *base=B[z++];
            for(char ch:word[i]){
                int d=ch-'0';base[h++]=loc[first[i][d]][d];
            }
            int a=tag[i];
            if(a){
                int v=normal[i],positive=word[i][0]=='0';
                if(v>0){
                    assert(v<=K[a]);
                    base[h++]=off[a]+2*(v-1)+positive;
                }else{
                    assert(v<0 && v>=-3);
                    int& x=id[a][-v];
                    if(!x){
                        x=m+t;
                        norm[t++]=positive?a:-a;
                        if(a<=2+present)pair(x,AX+a-1);
                    }
                    base[h++]=x;
                }
            }
            assert(h==3);
        }
        assert(m+t==AX && m>=15 && z==T);
        // Initial edges, multiplicities and degrees.
        int d[30]{},deg[30]{};
        for(int j=0;j<T;j++)for(int h=0;h<3;h++){
            int x=B[j][h],y=B[j][(h+1)%3];
            d[x]++;
            if((g[x]|extra[x])>>y&1)return;
            g[x]|=1u<<y;g[y]|=1u<<x;
        }
        unsigned large=0,ordinary=0;
        for(int i=0;i<N;i++)if(d[i]==3)large|=1u<<i;else if(d[i]==2)ordinary|=1u<<i;
        if(weight(large)!=3)return;
        if(weight(ordinary)!=33-N)return;
        int maximum=0;
        int tri=0;
        for(int i=0;i<N;i++){
            assert(d[i]&&d[i]<=T-10);
            if(i>=AX)assert(d[i]==r[i-AX+1]);
            if(d[i]==3&&(g[i]&large))return;
            if(present&&d[i]==2&&!(g[i]&large))return;
            if(d[i]==3){
                int shared=weight(g[i]&ordinary);
                if(shared<30-N)return;
                if(shared+N-27<2)return;
            }
            int k=0,shared=0;
            for(unsigned q=g[i];q;q&=q-1){
                int j=low(q);
                k+=d[j]-1;shared+=(d[j]>1);
            }
            for(unsigned q=extra[i];q;q&=q-1)k+=d[low(q)];
            int need=(d[i]==1||shared<=1);
            if(!shared && d[i]==T-10)need=2;
            if(i>=AX && weight(extra[i])<need)return;
            k+=max(0,need-weight(extra[i]));
            if(d[i]+k>T-6)return;
            deg[i]=2*d[i]+max(need,weight(extra[i]));
            for(int j=0;j<i;j++){
                unsigned common=(g[i]|extra[i])&(g[j]|extra[j]);
                if(common&(common-1))return;
                tri+=common && ((g[i]|extra[i])>>j&1);
            }
        }
        if(tri!=3*T)return;
        for(int j=0;j<T;j++){
            auto [x,y,w]=B[j];
            if(deg[x]+deg[y]+deg[w]>N-12)return;
            if(d[x]+d[y]+d[w]>T-6)return;
        }
        // The root with the most ordinary mates. In the 321 case
        // first prefer a link to a different threefold.
        auto priority=[&](int x,int y,int z){
            if(d[x]!=3)return 0;
            if(d[y]<d[z])swap(y,z);
            int k=d[y]+d[z];
            if(k!=12-R)return 0;
            int link=weight(g[y]&large)>1;
            return 10+(R==9?10*link:0)+weight(g[x]&ordinary);
        };
        for(int j=0;j<T;j++){
            auto [x,y,z]=B[j];
            if(R==9&&d[x]+d[y]+d[z]>=7)return;
            maximum=max({maximum,priority(x,y,z),priority(y,x,z),priority(z,x,y)});
        }
        if(present&&priority(AX,AX+1,AX+2)<maximum)return;
        auto send=[&](int kind){
            ++lines;
            if(!emitted)return;
            cout<<N<<" "<<kind<<" "<<m<<" "<<AX<<" "<<colours;
            for(int i=0;i<t;i++)cout<<" "<<norm[i];
            for(int i=1;i<=2+present;i++)cout<<" "<<i;
            for(int j=0;j<T;j++)for(int v:B[j])cout<<" "<<v;
            cout<<'\n';
        };
        send(8);
        if(!present && t>=2 && abs(norm[t-1])==3 && norm[t-1]==-norm[t-2])send(9);
    }
};
int main(int argc,char** argv){
    assert(argc==2||argc==3);
    int val=stoi(argv[1]);
    emitted=(argc==3);
    N=val%100;
    r[1]=val/10000;r[2]=val/1000%10;r[3]=val/100%10;
    present=(r[3]!=0);
    AX=N-2-present;
    T=R+r[1]+r[2]+r[3]-2*present;
    for(int i=1;i<=3;i++)K[i]=max(0,r[i]-present);
    assert(T==13 && N<=30 && r[1]==3 && r[2]==2 && (r[3]==10-R || (R==8 && !r[3])));
    ios::sync_with_stdio(false);cin.tie(nullptr);
    long long total=0;int n=0;
    for(;;){
        Record f;
        if(!f.input())break;
        f.repeat(0,f.p,0,0);
        total+=f.lines;n++;
        if(n%100==0)cerr<<"progress "<<val<<" "<<n<<" visits "<<visits<<" total "<<total<<endl;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"words "<<val<<" "<<n<<" visits "<<visits<<" total "<<total<<endl;
}
