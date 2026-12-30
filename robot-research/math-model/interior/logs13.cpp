// Exact reduction after relations.cpp at order 13, for 047c.
// No logarithms are evaluated. A row is a linear form in 26 log ratios.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;
using Word = __uint128_t;
using T = long long;
constexpr int n = 13, N = 2*n;
using Row = array<T,N>;

#ifdef NDEBUG
#error Enable assertions
#endif

Word parse(const string& s){
    Word value=0;
    assert(!s.empty() && s.size()<=24);
    for(char c:s){
        assert(c>='0' && c<='9');
        value=value*10+c-'0';
    }
    assert(!(value>>78));
    return value;
}

Row sub(const Row& a,const Row& b,T x=1,T y=1){
    Row r;
    for(int k=0;k<N;++k){
        // Two signed products of 55-bit magnitudes fit in 128 bits.
        __int128 z=__int128(a[k])*x-__int128(b[k])*y;
        assert(z<=(1LL<<55) && z>=-(1LL<<55));
        r[k]=T(z);
    }
    return r;
}

Row norm(Row a){
    T d=0;
    for(T v:a){
        d=gcd(d,v);
        if(d==1)return a;
    }
    if(d)for(T& v:a)v/=d;
    return a;
}

Row logvar(int a,int i){
    Row z{};
    if(i==1 || i==2)z[2*a+i-1]=1;
    else{
        assert(i==3);
        z[2*a]=z[2*a+1]=-1;
    }
    return z;
}

struct Linear {
    vector<Row> rel;
    vector<int> axis;

    Row apply(Row a)const{
        for(int p=0;p<int(axis.size());++p){
            int j=axis[p];
            if(a[j])a=norm(sub(a,rel[p],rel[p][j],a[j]));
        }
        return a;
    }

    bool add(Row a){
        a=apply(a);
        for(int j=0;j<N;++j)if(a[j]){
            if(a[j]<0)for(T& v:a)v=-v;
            rel.push_back(norm(a));
            axis.push_back(j);
            return true;
        }
        return false;
    }

    // Unlike apply(), keep a common positive scale for all the forms.
    vector<Row> reduce(vector<Row> v)const{
        for(int p=0;p<int(axis.size());++p){
            int j=axis[p];
            T q=rel[p][j],d=0;
            for(auto& a:v){
                T x=a[j];
                if(!x && q==1){d=1;continue;}
                a=sub(a,rel[p],q,x);
                if(d!=1)for(T y:a){
                    d=gcd(d,y);
                    if(d==1)break;
                }
            }
            if(d>1)for(auto& a:v)for(T& y:a)y/=d;
        }
        return v;
    }
};

// All forms must be strictly negative. Positive combinations can
// certify a contradiction. When the list gets long, simply pass it on.
bool impossible(vector<Row> rows){
    while(!rows.empty()){
        sort(rows.begin(),rows.end());
        rows.erase(unique(rows.begin(),rows.end()),rows.end());
        if(binary_search(rows.begin(),rows.end(),Row{}))return true;
        if(rows.size()>50)return false;
        int p=-1,score=3000;
        for(int j=0;j<N;j++){
            int a=0,b=0;
            for(auto& r:rows){a+=r[j]>0;b+=r[j]<0;}
            if(a+b && a*b-a-b<score){score=a*b-a-b;p=j;}
        }
        assert(p!=-1);
        vector<Row> next;
        for(auto& a:rows){
            if(!a[p])next.push_back(a);
            if(a[p]>0)for(auto& b:rows)if(b[p]<0)
                next.push_back(norm(sub(b,a,a[p],b[p])));
        }
        rows.swap(next);
    }
    return false;
}

struct Record {
    string name,octants,fields[4];
    Word g[4];
    int col[n];
    Linear lin;

    bool read(){
        if(!(cin>>name))return false;
        cin>>octants;
        for(string& x:fields)cin>>x;
        assert(cin && name.size()==14 && name[0]==63+n && octants.size()==n);
        for(int a=0;a<n;a++){
            col[a]=octants[a]-'0';
            assert(col[a]>=0 && col[a]<=3);
        }
        for(int i=0;i<4;i++)g[i]=parse(fields[i]);
        return true;
    }

    bool has(int i,int a,int b)const{
        if(a>b)swap(a,b);
        return (g[i]>>(b*(b-1)/2+a))&1;
    }

    Row equality(int i,int a,int b)const{
        int d=col[a]^col[b];
        return sub(logvar(a,i),logvar(b,i),1,d==0 || d==i ? 1 : -1);
    }

    int test(){
        vector<Row> terms;
        for(int b=0;b<n;b++)for(int a=0;a<b;a++){
            for(int i=1;i<=3;i++)if(has(i,a,b))lin.add(equality(i,a,b));
            if(has(0,a,b)){
                int d=col[a]^col[b];
                assert(d!=0);
                int j=d%3+1,k=j%3+1;
                terms.push_back(sub(logvar(a,j),logvar(b,j),1,-1));
                terms.push_back(sub(logvar(a,k),logvar(b,k),-1,1));
            }
        }
        vector<Row> f;
        bool more=true;
        while(more){
            more=false;
            f=lin.reduce(terms);
            for(int i=0;i<int(f.size());i++){
                if(f[i]==Row{})return 1;
                // Equal terms in exp(u)+exp(w)=1 have equal partners.
                for(int j=0;j<i;j++)if(f[i]==f[j] && f[i^1]!=f[j^1]){
                    if(lin.add(sub(f[i^1],f[j^1])))more=true;
                }
            }
        }
        if(impossible(f))return 2;
        for(int b=0;b<n;b++)for(int a=0;a<b;a++){
            int d=col[a]^col[b];
            if(!d && lin.apply(equality(1,a,b))==Row{} &&
                       lin.apply(equality(2,a,b))==Row{})return 3;
            for(int i=1;i<=3;i++)if((!d || d==i) && lin.apply(equality(i,a,b))==Row{}){
                // Common plane normal. No second interior normal is possible.
                for(int k=0;k<n;k++)if(k!=a && k!=b && has(0,a,k) && has(0,b,k))
                    return 4;
                // A perpendicular pair with this normal must be in the input graph.
                int bit=b*(b-1)/2+a;
                if(has(0,a,b) && !(((name[1+bit/6]-63)>>(5-bit%6))&1))return 5;
            }
        }
        return 0;
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    long long t[6]{};
    for(;;){
        Record s;
        if(!s.read())break;
        int j=s.test();
        ++t[j];
        if(!j){
            cout<<s.name<<" "<<s.octants;
            for(auto& x:s.fields)cout<<" "<<x;
            cout<<'\n';
        }
    }
    cout.flush();
    assert(cin.eof() && cout.good());
    cerr<<"Passed, zero, sign, duplicate, common normal, missed side\n";
    for(auto count:t)cerr<<count<<" ";
    cerr<<'\n';
}
