// Real flat twelve-basis systems, rooted at one of their bases.
// 0 denotes the loose basis in 085d. 33 and 41 denote flat12.txt lines.
// The input lists disjoint basis words and the maps to one chosen image.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Mask=__uint128_t;
int first_bit(Mask u){
    uint64_t low=u;
    return low ? countr_zero(low) : 64+countr_zero(uint64_t(u>>64));
}
int weight(Mask u){
    return popcount(uint64_t(u))+popcount(uint64_t(u>>64));
}

struct Map{int f[4],t[11];};
struct Choice{int c,u,v;};
struct Record{
    int pattern, wings, size, order;
    Record(int p,int N):pattern(p),wings(p?2:0),size(11-wings),order(N){}
    int s[4]{},delta=0;
    string word[11];
    int label[11]{},normal[11]{};
    unsigned used[11]{},adj[11]{},paired[11]{};
    int first[11][4]{};
    vector<Choice> choices;
    vector<array<Mask,128>> images;
    long long lines=0;

    bool input(){
        if(!(cin>>s[1]>>s[2]>>s[3]>>delta))return false;
        int idx[11][11][4]{};
        for(int i=0;i<size;i++)cin>>word[i];
        for(int i=0;i<size;i++)cin>>normal[i];
        for(int i=0;i<size;i++){
            if(word[i].size()==2)label[i]=(word[i][0]-'0')^(word[i][1]-'0');
            for(char ch:word[i])first[i][ch-'0']=i;
            for(int j=0;j<i;j++)if(label[i]&&label[i]==label[j]&&normal[i]==normal[j]){
                // One free normal used on two distinct sides.
                assert(normal[i]<0 && word[i]==word[j] && !paired[i] && !paired[j]);
                adj[i]|=1<<j;adj[j]|=1<<i;
                paired[i]=1<<j;paired[j]=1<<i;
            }
        }

        // A shared interior has one octant. Two sides in the same plane
        // cannot share an interior. Candidates are ordered by (i,j,c).
        for(int i=0;i<size;i++)for(int j=i+1;j<size;j++)if(!label[i]||label[i]!=label[j]){
            for(char ch:word[i])if(word[j].find(ch)!=string::npos){
                int c=ch-'0';
                choices.push_back({c,i,j});
                idx[i][j][c]=idx[j][i][c]=choices.size();
            }
        }
        assert(choices.size()<=128);
        int k;cin>>k;
        Map inv{};
        for(int h=0;h<k;h++){
            Map a;
            for(int& v:a.f)cin>>v;
            for(int i=0;i<size;i++)cin>>a.t[i];
            if(!h){
                for(int i=0;i<4;i++)inv.f[a.f[i]]=i;
                for(int i=0;i<size;i++)inv.t[a.t[i]]=i;
                continue;
            }
            array<Mask,128> row{};
            Mask total=0;
            for(int z=0;z<(int)choices.size();z++){
                auto [c,i,j]=choices[z];
                int im=idx[inv.t[a.t[i]]][inv.t[a.t[j]]][inv.f[a.f[c]]];
                assert(im);
                row[z]=Mask(1)<<(im-1);
                total|=row[z];
            }
            assert(weight(total)==(int)choices.size());
            images.push_back(row);
        }
        assert(cin && k>0);
        return true;
    }

    bool canonical(Mask m){
        // No image can contain the first differing choice.
        for(const auto& row:images){
            Mask v=0;
            for(Mask u=m;u;u&=u-1)v|=row[first_bit(u)];
            Mask d=m^v;
            if((d&-d)&v)return false;
        }
        return true;
    }

    bool full(int i){
        if(!label[i]||!normal[i])return false;
        int cost=popcount(used[i]);
        if(paired[i])cost+=popcount(used[countr_zero(paired[i])]);
        return cost>=size-4-s[label[i]];
    }

    void repeat(int start,int count,Mask mask){
        if(!count){emit();return;}
        for(int k=start;k+count<=(int)choices.size();k++){
            auto [c,i,j]=choices[k];
            int b=1<<c;
            if((used[i]|used[j])&b)continue;
            if((adj[i]&(1<<j)) || (adj[i]&adj[j]))continue;
            if(full(i)||full(j))continue;
            bool square=false;
            for(unsigned a=adj[i];a;a&=a-1)if(adj[countr_zero(a)]&adj[j])square=true;
            if(square)continue;
            Mask next=mask|(Mask(1)<<k);
            if(!canonical(next))continue;
            adj[i]|=1<<j;adj[j]|=1<<i;
            used[i]|=b;used[j]|=b;
            first[j][c]=i;
            repeat(k+1,count-1,next);
            first[j][c]=j;
            adj[i]^=1<<j;adj[j]^=1<<i;
            used[i]^=b;used[j]^=b;
        }
    }

    bool desired(){
        if(!pattern)return true;
        int counts[4]{};
        for(int i=0;i<size;i++){
            int d=popcount(adj[i]);
            if(pattern==33){
                if(d>1)return false;
                if(label[i]&&!normal[i]&&d)return false;
            }
            if(pattern==41){
                if(d>2)return false;
                if(label[i]&&!normal[i]&&d)return false;
                counts[d]++;
                if(d==2)for(unsigned t=adj[i];t;t&=t-1)
                    if(popcount(adj[countr_zero(t)])!=1)return false;
            }
        }
        if(pattern==41 && counts[2]!=2)return false;
        return true;
    }

    void emit(){
        if(!desired())return;
        int loc[11][4]{},norm[30]{},id[4][12]{},t=0,m=0;
        string colours;
        for(int c=0;c<4;c++)for(int i=0;i<size;i++)
            if(word[i].find(char('0'+c))!=string::npos && first[i][c]==i){
                loc[i][c]=m++;colours.push_back(char('0'+c));
            }
        int x=order-3;
        int b[12][3]={{x,x+1,x+2}};
        for(int i=0;i<wings;i++){
            b[1+i][0]=x+i;
            b[1+i][1]=m+t;
            norm[t++]=-i-1;
            b[1+i][2]=m+t;
            norm[t++]=i+1;
        }
        unsigned g[30]{};
        auto edge=[&](int a,int d){g[a]|=1u<<d;g[d]|=1u<<a;};
        for(int i=0;i<size;i++){
            int h=0;
            auto& base=b[i+wings+1];
            for(char ch:word[i]){
                int c=ch-'0';
                base[h++]=loc[first[i][c]][c];
            }
            if(label[i]){
                int& z=id[label[i]][-normal[i]];
                if(!normal[i]){
                    assert(!z && label[i]<=wings);
                    z=m+2*(label[i]-1)+(word[i][0]=='0');
                }
                if(!z){
                    z=m+t;
                    norm[t++]=word[i][0]=='0'?label[i]:-label[i];
                    edge(z,x+label[i]-1);
                }
                base[h++]=z;
            }
            assert(h==3);
        }
        assert(m+t==x);
        for(auto& a:b)for(int j=0;j<3;j++)edge(a[j],a[(j+1)%3]);
        int tri=0;
        for(int i=0;i<order;i++)for(int j=0;j<i;j++){
            unsigned common=g[i]&g[j];
            if(common&(common-1))return;
            tri+=common && (g[i]>>j&1);
        }
        if(tri!=36)return;
        ++lines;
        cout<<order<<" "<<(wings?14:13)<<" "<<m<<" "<<x<<" "<<colours;
        for(int i=0;i<t;i++)cout<<" "<<norm[i];
        cout<<" 1 2 3";
        for(auto& a:b)for(int v:a)cout<<" "<<v;
        cout<<'\n';
    }
};

int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==3);
    int pattern=stoi(argv[1]),order=stoi(argv[2]);
    assert((pattern==0 && order==30) ||
           ((pattern==0||pattern==33||pattern==41) && order==29));
    long long total=0;
    for(;;){
        Record R(pattern,order);
        if(!R.input())break;
        int count=36-order-R.wings-R.delta;
        if(count>=0)R.repeat(0,count,0);
        total+=R.lines;
    }
    assert(cin.eof()&&cout.good());
    cerr<<"total "<<total<<endl;
}
