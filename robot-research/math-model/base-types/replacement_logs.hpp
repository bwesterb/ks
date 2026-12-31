// 056bp29. Necessary conditions in negative logarithms of absolute
// nonzero entries of transition matrices. See 057f and the note.
#pragma once
// Four missing pairs at size nine have 164 log variables.
// Five missing pairs have 169. Use a larger workspace in 056bp32.
template<int Size>struct LogFilter {
    static_assert(Size==8 || Size==9);
    static constexpr int MAX=Size==8?132:176;
    struct Slot{
        int sign=0,a=0,b=0;
    };
    // A product term has cost equal to the sum of at most four
    // variables. Index zero is padding and means zero cost.
    struct Word{
        int w[4];
    };
    struct Row{
        int64_t t[MAX];
        void add(const Word& a,int s){for(int i:a.w)t[i]+=s;}
    };
    Slot mat[Size][Size][3][3];
    int d,n;
    bool pivot[MAX];
    Row basis[MAX];
    int mate[MAX];
    int64_t q[MAX][MAX];
    int free;
    int sign[Size][Size];
    long long pass[3]{};
    void setup(int m){
        assert(m<=Size);n=m;d=0;
        mate[0]=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            int t=sign[i][j];
            auto& w=mat[i][j];
            for(int u=0;u<3;u++)for(int v=0;v<3;v++)w[u][v]={forms[t].a[u][v],0,0};
            // Contact, sharing, and no contact respectively.
            int a=t<288?4:t<432?2:9;
            assert(d+a<MAX);
            if(a==9){
                for(int u=0;u<3;u++)for(int v=0;v<3;v++)w[u][v].a=d+1+3*u+v;
            }else{
                int code=a==4?t/32:(t-288)/16;
                int x=code/3,y=code%3;
                int p[2],r[2],b=0,c=0;
                for(int u=0;u<3;u++){
                    if(u!=x)p[b++]=u;
                    if(u!=y)r[c++]=u;
                }
                for(int u=0;u<2;u++){
                    if(a==4){
                        w[p[u]][y].a=d+1+u;
                        w[x][r[u]].a=d+3+u;
                    }
                    for(int v=0;v<2;v++){
                        auto& h=w[p[u]][r[v]];
                        if(a==4){h.a=d+2-u;h.b=d+4-v;}
                        else h.a=d+1+(u^v);
                    }
                }
            }
            for(int k=0;k<a;k++)mate[d+1+k]=a==9?0:d+1+(k^1);
            d+=a;
            for(int u=0;u<3;u++)for(int v=0;v<3;v++)mat[j][i][v][u]=w[u][v];
        }
        assert(d<MAX);
        fill(pivot,pivot+d+1,false);
    }
    // Cross multiply to eliminate column i in a. Divide by the gcd.
    // A nonzero row of one weak sign contradicts strict positivity.
    bool reduce(Row& a,const Row& b,int i,int begin){
        int64_t l=a.t[i],r=b.t[i];
        assert(abs(l)<1000000000&&abs(r)<1000000000);
        int64_t h=0,lo=0,hi=0;
        for(int k=begin;k<=d;k++){
            assert(abs(a.t[k])<1000000000&&abs(b.t[k])<1000000000);
            int64_t x=a.t[k]*r-b.t[k]*l;
            a.t[k]=x;
            if(!x)continue;
            if(h!=1)h=gcd(h,x);
            lo=min(lo,x);hi=max(hi,x);
        }
        if(!h)return true;
        if(!lo||!hi)return false;
        if(h>1)for(int k=begin;k<=d;k++)a.t[k]/=h;
        return true;
    }
    bool add(Row& a){
        for(int i=1;i<=d;i++)if(a.t[i]){
            if(!pivot[i]){
                if(a.t[i]<0)for(int k=i;k<=d;k++)a.t[k]=-a.t[k];
                bool neg=false;
                for(int k=i;k<=d;k++)neg|=a.t[k]<0;
                if(!neg)return false;
                basis[i]=a;pivot[i]=true;
                return true;
            }
            if(!reduce(a,basis[i],i,i))return false;
        }
        return true;
    }
    // Reduce the pivot equations and express every cost in free
    // coordinates with one common positive denominator.
    bool quotient(){
        int fr[MAX];int64_t D=1;
        free=0;
        for(int i=d;i>=1;i--){
            if(!pivot[i]){fr[free++]=i;continue;}
            for(int j=i+1;j<=d;j++)if(pivot[j]&&basis[i].t[j]){
                if(!reduce(basis[i],basis[j],j,i))return false;
            }
            int64_t v=basis[i].t[i];
            assert(0<v&&v<1000000000&&D<1000000000);
            D=lcm(D,v);
        }
        assert(D<1000000000);
        for(int i=0;i<=d;i++){
            int64_t z=pivot[i]?D/basis[i].t[i]:D;
            for(int k=0;k<free;k++){
                int64_t m=pivot[i]?-basis[i].t[fr[k]]:int(i==fr[k]);
                assert(abs(m)<1000000000);
                q[i][k]=m*z;
            }
        }
        return true;
    }
    bool same(int i,int j)const{
        for(int h=0;h<free;h++)if(q[i][h]!=q[j][h])return false;
        return true;
    }
    // Equal costs at contacts or 2-by-2 rotations give equal
    // complementary costs. Add the latter equations until stable.
    bool complementary(){
        while(true){
            if(!quotient())return false;
            bool extra=false;
            for(int i=1;i<=d;i++)if(mate[i])for(int j=1;j<i;j++)if(mate[j]){
                if(!same(i,j)||same(mate[i],mate[j]))continue;
                Row v{};v.t[mate[i]]=1;v.t[mate[j]]=-1;
                if(!add(v))return false;
                extra=true;
            }
            if(!extra)return true;
        }
    }
    // A strict comparison a < b needs some positive coefficient
    // in the projected difference b - a.
    bool less(const Word& a,const Word& b)const{
        for(int h=0;h<free;h++){
            long long x=0;
            for(int i:b.w)x+=q[i][h];
            for(int i:a.w)x-=q[i][h];
            if(x>0)return true;
        }
        return false;
    }
    // Each matrix equation R_ak R_kb = R_ab. First use all
    // single-term equalities, then test the strict inequalities.
    template<bool eq>bool visit(){
        for(int k=n-1;k>=0;k--)for(int a=0;a<n;a++)if(a!=k)for(int b=a+1;b<n;b++)if(b!=k){
            for(int i=0;i<3;i++)for(int j=0;j<3;j++){
                Word p[2][4];int count[2]{};
                auto c=mat[a][b][i][j];
                if(c.sign)p[c.sign<0][count[c.sign<0]++]={{c.a,c.b,0,0}};
                for(int l=0;l<3;l++){
                    auto x=mat[a][k][i][l],y=mat[k][b][l][j];
                    int z=x.sign*y.sign;
                    if(z)p[z>0][count[z>0]++]={{x.a,x.b,y.a,y.b}};
                }
                assert((!count[0])==(!count[1]));
                if constexpr(eq){
                    if(count[0]!=1||count[1]!=1)continue;
                    Row z{};z.add(p[0][0],1);z.add(p[1][0],-1);
                    if(!add(z))return false;
                }else{
                    int s=count[1]==1;
                    if(count[s]!=1||count[1-s]<=1)continue;
                    for(int u=0;u<count[1-s];u++)if(!less(p[s][0],p[1-s][u]))return false;
                }
            }
        }
        return true;
    }
    bool valid(int m){
        setup(m);
        if(!visit<true>())return false;
        pass[0]++;
        if(!complementary())return false;
        pass[1]++;
        if(!visit<false>())return false;
        pass[2]++;
        return true;
    }
};
using Filter=LogFilter<8>;
Filter check6,check7,check8;
