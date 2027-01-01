// 094. Incidences of the nine or ten bases off the chosen frame.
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
#ifdef CYCLES
constexpr int R=10;
#else
constexpr int R=9;
#endif
int emitted=0,loose=3;
long long visits=0;
struct Choice{Bits rows,slots;int c;};
struct Record{
    int s[4]{},p;
    string word[R];
    int tag[R]{},normal[R]{},first[R][4]{};
    unsigned adj[R]{};
    vector<Choice> choices;
    vector<vector<int>> images;
    int previous[10]{};
    long long lines=0;
    bool input(){
        if(!(cin>>s[1]>>s[2]>>s[3]>>p))return false;
        int idx[1<<R][4]{};
        for(int i=0;i<R;i++)cin>>word[i];
        for(int i=0;i<R;i++)cin>>normal[i];
        for(int i=0;i<R;i++){
            if(word[i].size()==2)tag[i]=(word[i][0]-'0')^(word[i][1]-'0');
            for(char ch:word[i])first[i][ch-'0']=i;
            for(int j=0;j<i;j++)if(tag[i]&&tag[i]==tag[j]&&normal[i]==normal[j]&&word[i]==word[j]){
                assert(!adj[i] && !adj[j]);
                adj[i]|=1<<j;adj[j]|=1<<i;
            }
        }
        // A shared interior specifies its rows and common octant.
        // Two sides in the same plane cannot share one.
        for(unsigned v=1;v<(1u<<R);v++){
            if(weight(v)!=2)continue;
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
            // Redundant at these side counts, kept as a consistency test.
            for(int i=1;i<=3;i++)
                if(weight(v)>R-3-s[i]+int(bool(planes&(1u<<i))))common=0;
            for(unsigned q=common;q;q&=q-1){
                int h=low(q);Bits z=0;
                for(unsigned t=v;t;t&=t-1)z|=Bits(1)<<(4*low(t)+h);
                choices.push_back({v,z,h});idx[v][h]=choices.size();
            }
        }
        int k;cin>>k;
        int ip[4]{},it[R]{};
        for(int h=0;h<k;h++){
            int f[4],t[R];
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
    void repeat(int start,int remaining,int len,Bits used){
        visits++;
        if(!remaining){emit();return;}
        for(int k=start;k<(int)choices.size();k++){
            auto [v,z,h]=choices[k];
            int cost=weight(v)-1;
            if((z&used)||cost>remaining)continue;
            // A shorter path between two rows rules out identifying
            // the new interior.
            bool ok=true;
            for(unsigned q=v;q;q&=q-1){
                int i=low(q);
                if(R==10 && weight(adj[i])+(normal[i]>0)>=2)ok=false;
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
            repeat(k+1,remaining-cost,len+1,used|z);
            for(unsigned q=v;q;q&=q-1){
                int j=low(q);first[j][h]=j;adj[j]^=v^(1u<<j);
            }
        }
    }
    bool best(){
        if(R==10){
            int isolated=0;
            for(int i=0;i<R;i++){
                int degree=weight(adj[i])+(normal[i]>0);
                if(degree==1||degree>2)return false;
                isolated+=degree==0;
            }
            return isolated==3;
        }
        unsigned graph[13]{14,1,1,1};
        int isolated=0;
        for(int i=0;i<9;i++){
            int y=i+4,a=tag[i];
            graph[y]=adj[i]<<4;
            if(normal[i]>0){graph[y]|=1u<<a;graph[a]|=1u<<y;}
            if(!graph[y])isolated++;
        }
        if(loose<0 ? isolated>=-loose : isolated<loose)return false;
        int target=0;
#ifdef ADJACENT
        int best_score=0;
#endif
#ifdef SECOND
        bool higher=false;
#endif
        for(int i=0;i<13;i++)if(weight(graph[i])==3){
            int n=0,small=3,mid=0;
            for(unsigned q=graph[i];q;q&=q-1){
                int y=weight(graph[low(q)])-1;
                n+=y;small=min(small,y);mid+=y==1;
            }
            int score=n*16+small*4+mid;
            if(i==0)target=score;
#ifdef ADJACENT
            best_score=max(best_score,score);
#elif defined(SECOND)
            // Extra run rooted at 022 with a better root of type 112.
            if(i==0)assert(target==64);
            higher|=score>target;
            if(score>70)return false;
#else
            if(score>target)return false;
#endif
        }
#ifdef ADJACENT
        // A 002 or 012 root with an overall maximum of 011 or 111.
        assert(target==32 || target==49);
        return best_score==34 || best_score==55;
#elif defined(SECOND)
        return higher;
#else
        return true;
#endif
    }
    void emit(){
        if(!best())return;
        // Interiors first, then old pairs and free normals, then axes.
        int loc[R][4]{},norm[20]{},id[4][5]{},off[4]{},t=0,m=0;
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
                    assert(v<0 && v>=-4);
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
        int d[30]{},deg[30]{},bound[30]{};
        for(int j=0;j<T;j++)for(int h=0;h<3;h++){
            int x=B[j][h],y=B[j][(h+1)%3];
            d[x]++;
            if((g[x]|extra[x])>>y&1)return;
            g[x]|=1u<<y;g[y]|=1u<<x;
        }
        int tri=0;
        for(int i=0;i<N;i++){
            assert(d[i]&&d[i]<=2);
            if(i>=AX)assert(d[i]==r[i-AX+1]);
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
            bound[i]=k;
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
            if(R==10 && d[x]+d[y]+d[w]==5 && bound[x]+bound[y]+bound[w]>4+s[1]+s[2]+s[3])return;
        }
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
    }
};
int main(int argc,char** argv){
    assert(3<=argc&&argc<=4);
    int val=stoi(argv[1]);
    emitted=(argc==4);loose=stoi(argv[2]);
    assert(loose>=-5 && loose<=5 && (R!=10 || loose==3));
    N=val%100;
    r[1]=val/10000;r[2]=val/1000%10;r[3]=val/100%10;
    present=(r[3]!=0);
    AX=N-2-present;
    T=R+r[1]+r[2]+r[3]-2*present;
    for(int i=1;i<=3;i++)K[i]=max(0,r[i]-present);
    assert(T==13 && N==29 && val==(R==10?22129:22229));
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
