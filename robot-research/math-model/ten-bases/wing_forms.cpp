// Ten geometric bases with a proposed forced one. See 089.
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
int N,AX,W,R;
struct Choice{Bits rows,slots;int c;};
struct Record{
    int a,b,c,delta;
    string word[9];
    int tag[9]{},normal[9]{},first[9][4]{};
    unsigned adj[9]{};
    vector<Choice> choices;
    vector<vector<int>> images;
    int previous[4]{};
    long long lines=0;
    bool input(){
        if(!(cin>>a>>b>>c>>delta))return false;
        int idx[512][4]{};
        for(int i=0;i<R;i++)cin>>word[i];
        for(int i=0;i<R;i++)cin>>normal[i];
        for(int i=0;i<R;i++){
            if(word[i].size()==2)tag[i]=(word[i][0]-'0')^(word[i][1]-'0');
            for(char ch:word[i])first[i][ch-'0']=i;
            for(int j=0;j<i;j++)if(tag[i]&&tag[i]==tag[j]&&normal[i]==normal[j]){
                assert(normal[i]<0 && word[i]==word[j] && !adj[i] && !adj[j]);
                adj[i]|=1<<j;adj[j]|=1<<i;
            }
        }
        // A shared interior specifies its rows and common octant.
        // Two sides in the same plane cannot share one.
        for(unsigned v=1;v<(1u<<R);v++){
            if(weight(v)<2||weight(v)>R-4-c)continue;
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
        assert(1<=len&&len<=4);
        for(const auto& row:images){
            int sorted[4];
            for(int i=0;i<len;i++){
                int j=i,t=row[previous[i]];
                while(j>0 && sorted[j-1]>t){sorted[j]=sorted[j-1];--j;}
                sorted[j]=t;
            }
            if(lexicographical_compare(sorted,sorted+len,previous,previous+len))return false;
        }
        return true;
    }
    void repeat(int start,int remaining,int len,Bits used){
        if(!remaining){emit();return;}
        for(int k=start;k<(int)choices.size();k++){
            auto [v,z,h]=choices[k];
            int cost=weight(v)-1;
            if((z&used)||cost>remaining)continue;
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
            assert(len<4);previous[len]=k;
            if(!canonical(len+1))continue;
            for(unsigned q=v;q;q&=q-1){
                int j=low(q);first[j][h]=low(v);adj[j]|=v^(1u<<j);
            }
            repeat(k+1,remaining-cost,len+1,used|z);
            for(unsigned q=v;q;q&=q-1){
                int j=low(q);first[j][h]=j;adj[j]^=v^(1u<<j);
            }
        }
    }
    void emit(){
        // Number interiors first, then the second wing if present,
        // other normals, and finally the three axes.
        int loc[9][4]{},norm[12]{-3,3},id[4][10]{},t=2*W-2,m=0;
        string colours;
        for(int h=0;h<4;h++)for(int i=0;i<R;i++)
            if(word[i].find(char('0'+h))!=string::npos && first[i][h]==i){
                loc[i][h]=m++;colours.push_back(char('0'+h));
            }
        int B[10][3]={{AX,AX+1,AX+2},{m,m+1,AX+2}};
        unsigned g[30]{};
        auto edge=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
        for(int i=0;i<R;i++){
            int h=0;
            auto& base=B[i+W];
            for(char ch:word[i]){
                int d=ch-'0';base[h++]=loc[first[i][d]][d];
            }
            if(tag[i]){
                int& z=id[tag[i]][-normal[i]];
                if(!z){
                    assert(t<12);
                    z=m+t;
                    norm[t++]=word[i][0]=='0'?tag[i]:-tag[i];
                    edge(z,AX+tag[i]-1);
                }
                base[h++]=z;
            }
            assert(h==3);
        }
        assert(m+t==AX);
        for(auto& base:B)for(int j=0;j<3;j++)edge(base[j],base[(j+1)%3]);
        int tri=0;
        for(int i=0;i<N;i++)for(int j=0;j<i;j++){
            unsigned common=g[i]&g[j];
            if(common&(common-1))return;
            tri+=common && (g[i]>>j&1);
        }
        if(tri!=30)return;
        ++lines;
        cout<<a<<" "<<b<<" "<<c<<" "<<colours;
        for(int i=0;i<t;i++)cout<<" "<<norm[i];
        for(int i=W;i<10;i++)for(int v:B[i])cout<<" "<<v;
        cout<<'\n';
    }
};
int main(int argc,char** argv){
    assert(argc==3);
    W=stoi(argv[1]);N=stoi(argv[2]);R=10-W;AX=N-3;
    assert(1<=W && W<=2 && 27-W<=N && N<=31-W);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    long long total=0;int n=0;
    for(;;){
        Record f;
        if(!f.input())break;
        if(31-W-N>=f.delta)f.repeat(0,31-W-N-f.delta,0,0);
        total+=f.lines;n++;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"words "<<n<<" total "<<total<<endl;
}
