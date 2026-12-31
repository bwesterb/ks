// Fixed names: 0...5 are the leaves at A, 6...9 at B.
// Within pair i, leaf 2i has slope t_i, 2i+1 has slope -1/t_i.
using Mask = unsigned;
constexpr Mask bit(int i){return 1u<<i;}
int first(Mask s){return __builtin_ctz(s);}
int count(Mask s){return __builtin_popcount(s);}
template<class F> void each(Mask s,F f){
    for(;s;s&=s-1)f(first(s));
}
using Z = long long;
struct Row {
    int code[3][2];  // directed quarter-turn code, -1 absent
    Mask hits[3]{},alive[3]{},side=0,total=0;
    int cost=0,complete=-1;
    Row(){
        for(auto& c:code)c[0]=c[1]=-1;
    }
};
struct Stars {
    int c=0;
    Z slope[10]{}; // Scaled slope of the mate, indexed by hit leaf.
    Mask extra[10]{},chosen[10]{},side=0,ok=~Mask(0),bad[4]{};
    vector<Row> rows;
    static constexpr int off(int j){return j?3:0;}
    static constexpr int order(int j){return j?2:3;}
    static int index(int j,int d){
        int n=order(j),i=off(j)+n-1-d%n;
        return 2*i+1-(d/n)%2;
    }
    static int side_of(int j,int d){
        int q=d/order(j);
        return (q==0||q==3)?1:-1;
    }
    static Mask demand(int a,int s){return bit(2*a+(s>0));}
    static int separation(int j,int d,int e){
        int x=abs(d-e);
        return min(x,4*order(j)-x);
    }
    void initialise(const array<int,5>& r){
        for(int i=0;i<5;++i){
            slope[2*i]=-(Z(1)<<(29+r[i]));
            slope[2*i+1]=Z(1)<<(29-r[i]);
            for(int j=0;j<32;++j)chosen[2*i+((j>>i)&1)]|=bit(j);
        }
        for(int i=0;i<3;++i)for(int j=3;j<5;++j){
            if(abs(r[i]-r[j])!=5)continue;
            int a=2*i+(r[i]>r[j]),b=2*j+(r[j]>r[i]);
            assert(!extra[a]&&!extra[b]);
            extra[a]|=bit(b);extra[b]|=bit(a);
            bad[c++]=chosen[a]&chosen[b];
            side |= demand(a,a%2?1:-1)|demand(b,b%2?1:-1);
        }
        assert(c>=0&&c<=4);
        for(int i=0;i<c;++i)ok &= ~bad[i];
        Mask old[4]{};
        copy_n(bad,c,old);
        for(int i=0;i<c;++i)for(int j=0;j<c;++j)if(i!=j)bad[i]&=~old[j];
    }
    // With two hits at label j, the free slot's projected
    // slope z must obey all four strict sign inequalities.
    bool possible(const Row& r,int j,int x)const{
        int d=r.code[x][1-j];
        if(d<0)return true;
        Z g=slope[index(1-j,d)];
        for(int side:{-1,1}){
            Z lo=-(Z(1)<<60),hi=-lo;
            auto cut=[&](Z t,int dir){
                if(dir>0)lo=max(lo,t);
                else hi=min(hi,t);
            };
            cut(g/32,side_of(1-j,d));
            cut(32*g,-side);
            for(int i=0;i<3;++i)if(i!=x){
                int a=r.code[i][j],p=index(j,a);
                cut(slope[p^1],-side*side_of(j,a)*(slope[p]>0?1:-1));
            }
            if(lo<hi)return true;
        }
        return false;
    }
    bool fill(Row& r)const{
        Mask common=0;
        for(int i=0;i<3;++i){
            auto& codes=r.code[i];
            for(int j:{0,1})if(codes[j]>=0){
                int a=index(j,codes[j]);
                if(common&extra[a]&~r.hits[i])return false;
                common|=bit(a);
                r.hits[i]|=bit(a);
                r.side|=demand(a,side_of(j,codes[j]));
                ++r.cost;
            }
            Mask free=~Mask(0);
            each(r.hits[i],[&](int a){free &= ~chosen[a];});
            r.alive[i]=free; r.total|=free;
            if(count(r.hits[i])==2){
                int a=index(0,codes[0]),b=index(1,codes[1]);
                if(!(ok&chosen[a]&~chosen[b])||!(ok&chosen[b]&~chosen[a]))return false;
                Z u=slope[a],v=slope[b];
                if(side_of(0,codes[0])*(32*v-u)<=0 ||
                   side_of(1,codes[1])*(32*u-v)<=0)return false;
                // Two projected hits cannot have a common neighbour.
                if(((extra[a]|bit(a^1))&(extra[b]|bit(b^1))))return false;
            }
        }
        for(int j:{0,1}){
            int h=0,x=-1;
            for(int i=0;i<3;++i)if(r.code[i][j]>=0)++h;else x=i;
            if(h==3){
                int minpos=-1;
                for(int i=0;i<3;++i)if(r.code[i][j]%3==0)minpos=r.code[i][j];
                assert(j==0&&minpos>=0);
                r.complete=minpos/3;
            }
            if(h==2&&!possible(r,j,x))return false;
        }
        return true;
    }
    void generate(){
        vector<vector<int>> hits[2];
        for(int j:{0,1}){
            int n=order(j);
            for(Mask s=0;s<bit(4*n);++s){
                vector<int> h;
                bool ok=true;
                each(s,[&](int d){
                    for(int e:h)if(d%n==e%n||separation(j,d,e)<=n)ok=false;
                    h.push_back(d);
                });
                if(ok)hits[j].push_back(h);
            }
        }
        for(auto& a:hits[0])for(auto& b:hits[1]){
            // A hits in increasing code order. Of slots with no A
            // hit use the earliest first when placing B hits.
            Row t;
            for(int i=0;i<int(a.size());++i)t.code[i][0]=a[i];
            auto place=[&](auto&& self,int k)->void{
                if(k==int(b.size())){
                    Row r=t;
                    if(fill(r))rows.push_back(r);
                    return;
                }
                for(int i=0;i<3;++i){
                    if(t.code[i][1]>=0)continue;
                    t.code[i][1]=b[k];
                    self(self,k+1);
                    t.code[i][1]=-1;
                    if(t.code[i][0]<0)break;
                }
            };
            place(place,0);
        }
        stable_sort(rows.begin(),rows.end(),[](auto& x,auto& y){return x.cost>y.cost;});
    }
};
map<string,array<int,5>> orders(){
    map<string,array<int,5>> ans;
    for(int a=0;a<=24;++a)for(int b=a+1;b<=24;++b)for(int c=b+1;c<=24;++c)
    for(int d=0;d<=24;++d)if(!min(a,d))for(int e=d+1;e<=24;++e){
        string key;

        for(int x:{a,b,c})for(int y:{d,e}){
            int k=x-y>5?4:x-y==5?3:x-y> -5?2:x-y== -5?1:0;
            key.push_back('0'+k);
        }

        string rev;
        for(char k:key)rev.insert(rev.begin(),char('4'-(k-'0')));
        if(rev<key)continue;
        ans.emplace(key,array<int,5>{a,b,c,d,e});
    }
    assert(ans.size()==123);
    return ans;
}
