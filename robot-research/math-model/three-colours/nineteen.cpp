// 073e. Generate a weighted support by putting back the neighbours
// of one maximum-weight vertex X. Input is graph6 for the non-neighbours.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include "squared_intervals.hpp"
using namespace std;
using Mask=unsigned;
using Graph=array<Mask,25>;
int first(Mask x){return countr_zero(x);}
Mask bit(int i){return 1u<<i;}
#include "large-stars/real_path_signs.hpp"

constexpr int Q=1<<14;
Graph A;
int n,r,d,a,N; // size of H, weight at X, degree at X, pairs, total vertices
int w[25],tau[25],need[25];
Mask all,low,free0,pick[10],hood[Q];
uint8_t alpha[Q],mass[Q],sizeS[Q];
vector<Mask> sets[2][6];
struct Family {Mask set,taken;int weight;};
Family fam[10][512];
int len[10];
struct Count {long long full,signs,ready;} stat[20];

void verify(){
    auto &s=stat[N];
    ++s.full;
    auto g=A;
    w[N-1]=r;
    for(int j=0;j<d;j++){
        int v=n+j;
        g[v]=bit(N-1)|pick[j];
        g[N-1]|=bit(v);
        if(j<2*a)g[v]|=bit(n+(j^1));
        for(auto u=pick[j];u;u&=u-1)g[first(u)]|=bit(v);
    }
    if(!Linear().reduce(g,N))return;
    ++s.signs;
    static cosine::Test ct;
    if(ct.refuted(N,g.data(),16))return;
    ++s.ready;
    for(int i=0;i<N;i++)cout<<w[i];
    for(int i=0;i<N;i++)cout<<" "<<g[i];
    cout<<"\n";
}

// All independent subsets of the first t labels, together with the
// vertices of H still compatible with them. Insert label t.
bool add(int t,Mask X){
    int &h=len[t+1];
    h=0;
    for(int j=0;j<len[t];j++){
        auto v=fam[t][j];
        fam[t+1][h++]=v;
        if(t<2*a&&(t&1)&&(v.taken&bit(t-1)))continue;
        v.set&=~X;
        v.weight+=w[n+t];
        if(alpha[v.set]+v.weight>6)return false;
        v.taken|=bit(t);
        fam[t+1][h++]=v;
    }
    return true;
}

void search(int i,Mask left,Mask must,int budget){
    if(i==d){
        if(!must&&!budget)verify();
        return;
    }
    bool paired=i<2*a;
    int pairsLeft=max(0,2*a-i-1);
    int slotsLeft=(d-1-i)*2-pairsLeft;
    int capLeft=r==1?(d-1-i)*(d-1)-pairsLeft:n;
    int minSize=max(2-int(paired),popcount(must)-capLeft);
    int maxSize=min(r==1?d-1-int(paired):n,popcount(left)-slotsLeft);
    if(minSize>maxSize)return;
    Mask prev=0;
    if(i>2*a)prev=pick[i-1];
    if(paired&&i)prev=pick[(i&1)?i-1:i-2];
    Mask allow=left;
    if(paired&&(i&1))allow&=~hood[pick[i-1]];
    int lo=max(1,budget-(d-1-i)*r);
    int hi=min(r,budget-(d-1-i));
    for(int q=lo;q<=hi;q++){
        w[n+i]=q;
        auto& pool=sets[paired][q];
        auto visit=[&](Mask s){
            if(popcount(must&~s)>capLeft)return;
            // Each vertex needs neighbour weight at least twice its own plus one.
            if(!paired&&r+mass[s]<=2*q)return;
            if(paired&&(i&1)){
                int p=w[n+i-1];
                if(r+p+mass[s]<=2*q||r+q+mass[pick[i-1]]<=2*p)return;
            }
            if(!add(i,s))return;
            pick[i]=s;
            search(i+1,left^s,must&~s,budget-q);
        };
        if(i>=2 && (1<<popcount(allow))<int(pool.size())*2){
            for(Mask s=allow;s>prev;s=(s-1)&allow){
                if(sizeS[s]<minSize||sizeS[s]>maxSize)continue;
                if(binary_search(pool.begin(),pool.end(),s))visit(s);
            }
        }else{
            for(auto k=upper_bound(pool.begin(),pool.end(),prev);k!=pool.end()&&*k<=allow;k++){
                Mask s=*k;
                if((s&~allow)||sizeS[s]<minSize||sizeS[s]>maxSize)continue;
                visit(s);
            }
        }
    }
}

void labelChoices(int budget){
    for(auto& row:sets)for(auto& pool:row)pool.clear();
    low=0;
    for(int i=0;i<n;i++){
        need[i]=2*w[i]+1-mass[A[i]];
        if(need[i]>r)return;
        if(popcount(A[i])==2||need[i]>0)low|=bit(i);
    }
    if(low&~free0)return;
    for(Mask s=1;s<=all;s++){
        if(s&~free0)continue;
        if(r==1&&sizeS[s]>d-1)continue;
        int minWeight=1;
        bool ok=true;
        for(auto u=s;u;u&=u-1){
            int i=first(u);
            if(A[i]&hood[u&(u-1)]){ok=false;break;} // common neighbour
            if((A[i]&s)&&tau[i]==w[i]){ok=false;break;}
            minWeight=max(minWeight,need[i]);
        }
        if(!ok)continue;
        int internal=popcount(hood[s]&s)/2;
        for(int p=0;p<=1;p++){
            if(sizeS[s]<2-p||(r==1&&sizeS[s]>d-1-p))continue;
            for(int q=max(minWeight,internal+p);q<=r;q++)
                sets[p][q].push_back(s);
        }
    }
    len[0]=1;
    fam[0][0]={all,0,0};
    for(a=0;a<=min(d/2,r);a++){
        if(d-a>6||popcount(free0)<2*(d-a))continue;
        if(r==1&&popcount(low)>d*(d-1)-2*a)continue;
        search(0,free0,low,budget);
    }
}

void weights(int i,int rem){
    if(i<n){
        for(int j=max(1,tau[i]);j<=r&&rem-j>=n-1-i+2*r+1;j++){
            w[i]=j;
            weights(i+1,rem-j);
        }
        return;
    }
    for(Mask u=1;u<=all;u++){
        int v=first(u);
        Mask b=u&(u-1);
        mass[u]=mass[b]+w[v];
        alpha[u]=max<int>(alpha[b],w[v]+alpha[b&~A[v]]);
        if(alpha[u]>6-r)return;
    }
    for(d=(rem+r-1)/r;d<=min(8,rem);d++){
        if(r==1&&(d<4||d>6))continue;
        if(2*(d-min(d/2,r))>n)continue;
        N=n+1+d;
        free0=all;
        if(r==1){
            for(int v=0;v<n;v++){
                if(popcount(A[v])>=d)free0^=bit(v);
                if(popcount(A[v])>d){free0=0;break;}
            }
        }
        if(free0)labelChoices(rem);
    }
}

void run(){
    all=bit(n)-1;
    for(int v=0;v<n;v++){
        int c=0;
        for(Mask u=A[v];u;u&=u-1)c+=bool(A[v]&A[first(u)]);
        tau[v]=c/2;
    }
    for(Mask u=1;u<=all;u++){
        int v=first(u);
        Mask b=u&(u-1);
        sizeS[u]=sizeS[b]+1;
        hood[u]=hood[b]|A[v];
        alpha[u]=max<int>(alpha[b],1+alpha[b&~A[v]]);
        if(alpha[u]>5)return;
    }
    if(!Linear().reduce(A,n))return;
    static cosine::Test ct;
    if(ct.refuted(n,A.data(),6))return;
    for(r=1;r<=5;r++){
        if(n>18-3*r||(r==1&&n<12))continue;
        weights(0,19-r);
    }
}

int main(){
    long long count=0;
    for(string s;cin>>s;){
        n=s[0]-63;
        assert(3<=n&&n<=14);
        A={};
        int k=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++,k++){
            if((s[1+k/6]-63)>>(5-k%6)&1){A[i]|=bit(j);A[j]|=bit(i);}
        }
        run();
        ++count;
    }
    cerr<<"inputs "<<count<<endl;
    for(int i=0;i<=19;i++){
        auto s=stat[i];
        if(s.full)cerr<<i<<" "<<s.full<<" "<<s.signs<<" "<<s.ready<<endl;
    }
}
