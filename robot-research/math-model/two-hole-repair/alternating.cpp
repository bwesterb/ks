// 107r. Missing field signs and alternating paths in three planes.
#include <algorithm>
#include <cstdlib>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Bits=unsigned;
int N,T,s,q,n,R,m,cap;
bool stream;
long long words,partitions,opportunities,records;
int signedtype(int x,int y){
    int i=x^y;
    return (x==0||y==0)?i:-i;
}
int code(int x,int y){int h=signedtype(x,y);return 2*(abs(h)-1)+(h<0);}
int sign(int e){return (e/2+1)*(e%2?-1:1);}

// Each path of length at least two repeats a permutation of the four octants.
// Orient it by its least octant word.
vector<string> seq[24];
int perm[24][24][12];
void init(){
    for(int h=1;h<=20;h++){
        auto& v=seq[h];
        auto transform=[](string t,int p[4]){
            for(auto& c:t)c='0'+p[c-'0'];
            return min(t,string(t.rbegin(),t.rend()));
        };
        int p[4]={0,1,2,3};
        string a;
        for(int i=0;i<=h;i++)a+='0'+i%4;
        do v.push_back(transform(a,p));
        while(next_permutation(p,p+4));
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
        assert(v.size()==(h==1?6:12));
        int j=0;
        do{
            for(int i=0;i<int(v.size());i++)
                perm[h][j][i]=lower_bound(v.begin(),v.end(),transform(v[i],p))-v.begin();
            j++;
        }while(next_permutation(p,p+4));
        assert(j==24);
    }
}
int len[16],word[16],beginning[16],ending[16];
// Compare the sorted prefix under all octant permutations. Equal-length
// paths use their smaller orientation and are sorted by that code.
bool least(int k){
    for(int j=1;j<24;j++){
        for(int u=0,v;u<k;u=v){
            v=u+1;
            while(v<k&&len[v]==len[u])v++;
            int a[16];
            for(int i=u;i<v;i++)a[i]=perm[len[i]][j][word[i]];
            sort(a+u,a+v);
            int i=u;
            while(i<v&&a[i]==word[i])i++;
            if(i==v)continue;
            if(a[i]<word[i])return false;
            break;
        }
    }
    return true;
}
// Side i uses interior slots slot[i],slot[i]+1 on path pos[i].
// normal[i] is its signed plane code, row[i] its particular centre.
int colour[24],slot[24],normal[24],freq[16],edge[16],old[16],row[24],pos[24];
Bits occ[16],seen[16],possible[6];
int oldcount[4],centres[4];
bool room(int c){
    // Mate of c needs a virtual slot on a path not using c.
    return (possible[edge[c]^1]&~occ[c])!=0;
}
void emit(){
    int rx[4]={};
    for(int i=1;i<=3;i++){
        rx[i]=1+oldcount[i];
        if(rx[i]>T-10)return;
        if(2+centres[i]+oldcount[i]>N-20-(rx[i]==T-10))return;
    }
    if(m==3&&((oldcount[1]>0)+(oldcount[2]>0)+(oldcount[3]>0)<2))return;
    for(int i=0;i<s;i++){
        int r=freq[i]+old[i],j=edge[i]/2+1;
        if(r+rx[j]>T-9+old[i])return;
    }
    for(int i=0;i<R;i++){
        int h=row[i],r=freq[h]+old[h];
        int z=(i>beginning[pos[i]])+(i+1<ending[pos[i]]);
        if(r+2+z>cap||r+1+(z>0)>T-8)return;
    }
    records++;
    if(!stream)return;
    cout<<N<<" 8 "<<n<<" "<<N-3<<" ";
    for(int i=0;i<n;i++)cout<<colour[i];
    for(int i=0;i<s;i++)cout<<" "<<sign(edge[i]);
    for(int i=0;i<s;i++)if(old[i])cout<<" "<<-sign(edge[i]);
    cout<<" 1 2 3";
    for(int i=0;i<R;i++)cout<<" "<<slot[i]<<" "<<slot[i]+1<<" "<<n+row[i];
    int v=n+s;
    for(int i=0;i<s;i++)if(old[i])
        cout<<" "<<n+i<<" "<<v++<<" "<<N-3+edge[i]/2;
    assert(v==N-3);
    cout<<" "<<N-3<<" "<<N-2<<" "<<N-1<<'\n';
}
// Barring contacts, the two plane rays in a pair using no side are
// interchangeable. Mark either sign as its blocker.
void extra(int b,int a){
    if(b==s){emit();return;}
    freq[b]=0;
    old[b]=1;
    occ[b]=0;
    for(int i=a;i<=3;i++){
        int e=2*(i-1);
        if(!possible[e]||!possible[e+1]||popcount(possible[e]|possible[e+1])<2)continue;
        edge[b]=e;
        centres[i]++;oldcount[i]++;
        extra(b+1,i);
        centres[i]--;oldcount[i]--;
    }
}
void mates(int b,int i,int left){
    if(left>b-i)return;
    if(i==b){
        opportunities++;
        extra(b,1);
        return;
    }
    old[i]=0;
    mates(b,i+1,left);
    if(!left||freq[i]>=T-10||!room(i))return;
    old[i]=1;
    int a=edge[i]/2+1;
    oldcount[a]++;
    mates(b,i+1,left-1);
    oldcount[a]--;
}
bool symmetry(int j){
    // Complete the reflection pattern on this path if a centre repeats.
    int h=-1,a=beginning[j],b=ending[j];
    for(int i=a;i<b;i++)for(int k=a;k<i;k++)if(row[i]==row[k]){
        if(h>=0&&i+k!=h)return false;
        h=i+k;
    }
    if(h>=0)for(int i=a;i<b;i++){
        int k=h-i;
        if(a<=k&&k<b&&normal[i]==normal[k]&&row[i]!=row[k])return false;
    }
    return true;
}
// Partition sides among centres in first-occurrence order. For identical
// path codes retain nondecreasing sequences of centre numbers.
void blocks(int i,int b){
    if(b+R-i<s-q)return;
    if(i==R){
        partitions++;
        mates(b,0,q-(s-b));
        return;
    }
    int j=pos[i],e=normal[i],a=e/2+1;
    bool last=i+1==ending[j];
    int prev=i>beginning[j]?row[i-1]:-1;
    int lo=0;
    if(len[j]==1&&j&&len[j-1]==1&&word[j-1]==word[j])lo=row[i-1];
    for(int c=lo;c<=b&&c<s;c++){
        if(c==b){
            edge[c]=e;
            freq[c]=0;occ[c]=0;seen[c]=0;
        }
        else if(edge[c]!=e||freq[c]>=T-10)continue;
        if(prev>=0&&(seen[prev]>>c&1))continue;
        row[i]=c;
        if(last){
            if(!symmetry(j))continue;
            if(j&&len[j]==len[j-1]&&word[j]==word[j-1]&&
               lexicographical_compare(row+beginning[j],row+i+1,
                                       row+beginning[j-1],row+beginning[j]))continue;
        }
        if(prev>=0){
            seen[prev]|=1u<<c;
            seen[c]|=1u<<prev;
        }
        Bits original=occ[c];
        occ[c]|=1u<<j;
        freq[c]++;
        centres[a]+=c==b;
        blocks(i+1,b+(c==b));
        centres[a]-=c==b;
        freq[c]--;
        occ[c]=original;
        if(prev>=0){
            seen[prev]^=1u<<c;
            seen[c]^=1u<<prev;
        }
    }
}
// Possible extra plane contacts occur at the two ends of each path.
void start(){
    int k=0;
    Bits used=0;
    int count[4]{};
    fill(possible,possible+6,0);
    for(int j=0;j<m;j++){
        const string& path=seq[len[j]][word[j]];
        for(int i=0;i<=len[j];i++)colour[k+j+i]=path[i]-'0';
        beginning[j]=k;
        auto allow=[&](int a,int b){
            for(int i=0;i<4;i++)if(i!=a&&i!=b)possible[code(a,i)]|=1u<<j;
        };
        int v=k+j;
        if(len[j]==1){
            allow(colour[v],colour[v+1]);
            allow(colour[v+1],colour[v]);
        }
        else for(int i:{0,len[j]}){
            int d=i?-1:1;
            int x=colour[v+i],y=x^colour[v+i+d]^colour[v+i+2*d];
            possible[code(x,y)]|=1u<<j;
        }
        for(int i=0;i<len[j];i++,k++){
            int u=k+j;
            slot[k]=u;
            pos[k]=j;
            int e=normal[k]=code(colour[u],colour[u+1]);
            used|=1u<<e;
            count[e/2+1]++;
        }
        ending[j]=k;
    }
    assert(k==R&&k+m==n);
    if(used!=63)return;
    for(int i=1;i<=3;i++)if(R-count[i]<6)return;
    words++;
    blocks(0,0);
}
void paths(int j,int r,int maxlen){
    if(j==m){if(!r)start();return;}
    int low=(r+m-j-1)/(m-j);
    for(int d=min(maxlen,r-(m-j-1));d>=low;d--){
        len[j]=d;
        for(int i=j&&d==len[j-1]?word[j-1]:0;i<(j?int(seq[d].size()):1);i++){
            word[j]=i;
            if(least(j+1))paths(j+1,r-d,d);
        }
    }
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc>=2&&argc<=5);
    init();
    T=atoi(argv[1]);
    stream=argc>=3;
    cap=T-(T>=14?7:6);
    for(N=26;N<=30;N++)for(s=7;s<=N-19;s++){
        if(argc>=4&&N!=atoi(argv[3]))continue;
        if(argc>=5&&s!=atoi(argv[4]))continue;
        m=N-2-s-T;
        if(m<3)continue;
        for(q=(m==3?2:0);q<=N-19-s;q++){
            n=N-3-s-q;
            R=T-1-q;
            if(m>R||R<9||3+q>cap)continue;
            words=partitions=opportunities=records=0;
            paths(0,R,R);
            cerr<<"N "<<N<<" T "<<T<<" s "<<s<<" q "<<q<<" m "<<m
                <<" words "<<words<<" parts "<<partitions<<" pairs "<<opportunities
                <<" records "<<records<<endl;
        }
    }
    assert(cout.good());
}
