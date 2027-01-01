// 107i. Complete R for each 12-ray outside graph supplied by the driver.
// The generated header is the graph and basis code in intersections.cpp.
#include "types.hpp"

struct Small {
    // Slots 0,1,2 block the axes. Other slots through h-1 are free labels.
    static constexpr int limit=18;
    Mask exterior[12],slots[6]{};
    uint64_t rejected;
    int h,k,s;
    Graph g;
    Basis b;
    int count[16]{}, mult[32]{},twin[32]{};
    vector<Mask> rows;
    Count stars[8]{}, forms[8]{},nodes[8]{},terminal[8]{},unresolved[8]{};

    bool read(){
        int q,n;
        if(!(cin>>q>>h>>n))return false;
        assert(q==6&&(h==5||h==6));
        rejected=0;
        for(int i=0;i<n;++i){
            int w;cin>>w;
            assert(w>=0&&w<int(bit(h)));
            rejected|=uint64_t(1)<<w;
        }
        for(int j=0;j<h;++j)cin>>slots[j];
        for(auto&v:exterior)cin>>v;
        assert(cin);
        return true;
    }

    // One row per independent representative of the required pairs
    // left in R when exactly A is chosen among S.
    void list(Mask C,Mask possible,Mask need) {
        if(!need){rows.push_back(C);return;}
        Mask at=0;
        each(j,need) {
            Mask a=b.row[j]&possible;
            if(!a)return;
            if(!at||popcount(a)<popcount(at))at=a;
        }
        each(i,at)list(C|bit(i),possible&~g.v[i],need&~b.at[i]);
    }

    void search(Graph allow,int depth){
        ++nodes[k];
        for(int i=s;i<allow.n;i++)if(popcount(g.v[i]|allow.v[i])<3)return;
        Mask best=0;
        int cost=1000;
        for(Mask row:rows) {
            int sum=0;
            each(i,row){
                Mask v=row&(bit(i)-1);
                if(g.v[i]&v){sum=1000;break;}
                sum+=popcount(allow.v[i]&v);
                if(sum>=cost)break;
            }
            if(!sum)return;
            if(sum<cost){cost=sum;best=row;}
        }
        if(!best){
            ++terminal[k];
            if(g.parity()){
                ++unresolved[k];
                if(unresolved[k]<=5){
                    cout<<s<<" "<<g.n;
                    for(int i=0;i<g.n;++i)cout<<" "<<g.v[i];
                    cout<<endl;
                }
            }
            return;
        }
        if((depth==5||depth==8||depth==11)&&!g.parity())return;
        each(i,best)each(j,allow.v[i]&best&(bit(i)-1)){
            allow.drop(i,j);
            Graph u=allow;
            auto near=[&](Mask z){Mask a=0; each(x,z)a|=g.v[x];return a;};
            each(x,(g.v[i]|near(g.v[i]))&u.v[j])u.drop(x,j);
            each(x,(g.v[j]|near(g.v[j]))&u.v[i])u.drop(x,i);
            each(x,g.v[i])each(y,g.v[j]&u.v[x])u.drop(x,y);
            g.set(i,j);
            search(u,depth+1);
            g.drop(i,j);
        }
    }

    void finish(){
        const int n=g.n;
        ++forms[k];
        Mask S=bit(s)-1, all=bit(n)-1;
        Graph allow;
        allow.n=n;
        for(int i=s;i<n;++i){
            Mask f=bit(i);
            for(int j=0;j<3;++j)each(t,f)f|=g.v[t];
            each(j,~f&(bit(i)-1))if(mult[i]+mult[j]<=5)allow.set(i,j);
        }
        for(int i=s;i<n;i++)if(popcount(g.v[i]|allow.v[i])<3)return;

        // Every axis blocker has a pair with both ends blocked by
        // another member of S (064 section 2).
        for(int i=0;i<3;i++){
            bool can=false;
            each(j,b.at[i]){
                bool ready=true;
                each(x,b.row[j]^bit(i))if(!((g.v[x]|allow.v[x])&(S^bit(i))))ready=false;
                can|=ready;
            }
            if(!can)return;
        }

        rows.clear();
        // These are precisely the choices among S which permit repair
        // on the outside using the recorded labels.
        for(Mask A=0;A<=S;++A){
            if((A&7)==7||(rejected>>(A&(bit(h)-1))&1))continue;
            Mask poss=all^S,need=bit(b.t)-1;
            each(i,A){ poss&=~g.v[i]; need&=~b.at[i]; }
            list(A,poss,need);
        }
        sort(rows.begin(),rows.end(),[](Mask l,Mask r){return popcount(l)<popcount(r);});
        for(int i=0;i<12;++i)g.v[n+i]=exterior[i]<<n;
        for(int j=0;j<h;++j)each(i,slots[j])g.set(j,n+i);
        g.n+=12; assert(!g.square());
        search(allow,0);
        g.n=n;
        for(int j=0;j<h;++j)each(i,slots[j])g.drop(j,n+i);
        for(int i=0;i<12;++i)g.v[n+i]=0;
    }

    // Add each pair in order of its smaller endpoint, introducing
    // new endpoints consecutively. Initially interchangeable private
    // endpoints are used in order within a pair.
    void attach(int i,int p,int low) {
        if(i==s){finish();return;}
        if(!p){attach(i+1,count[i+1],s);return;}
        int n=g.n;
        if(n+2>limit && low==n)return;
        for(int a=low;a<=n && a<limit;++a)for(int z=a+1;z<=n+(a==n) && z<limit;++z){
            if(((bit(a)|bit(z))&g.v[i])||g.edge(a,z))continue;
            if((twin[a]&&mult[a]==1&&mult[a-1]==1)||
               (twin[z]&&mult[z]==1&&mult[z-1]==1))continue;
            if(mult[a]>=4||mult[z]>=4)continue;
            g.n=max(n,z+1);
            g.set(i,a);g.set(i,z);g.set(a,z);
            ++mult[a];++mult[z];
            bool ok=true;
            b.add(bit(i)|bit(a)|bit(z));
            each(t,b.at[a]|b.at[z]){
                int sum=0;
                each(w,b.row[t])sum+=mult[w];
                if(sum>7)ok=false;
            }
            if(ok&&!g.square()){
                if(a==n)twin[z]=1;
                attach(i,p-1,a+1);
                if(a==n)twin[z]=0;
            }
            b.pop();
            --mult[a];--mult[z];
            g.drop(i,a);g.drop(i,z);g.drop(a,z);
            g.n=n;
        }
    }

    void allocate(int i,int rem){
        if(i==s) {
            if(rem)return;
            ++stars[k];g.n=s;
            attach(0,count[0],s);
            return;
        }
        int lo=(i<3||i>=h),outside=i<h?popcount(slots[i])/2:0;
        for(int t=lo;t<=min(rem,4-outside);++t){
            if(i>h&&t>count[i-1])break;
            count[i]=t;
            mult[i]=t+outside;
            allocate(i+1,rem-t);
            count[i]=mult[i]=0;
        }
    }
    void check(int cap){
        for(k=5;k<=cap;++k){
            for(s=6;s<=h+k-3;++s)allocate(0,k);
            cerr<<k<<" "<<h<<" "<<stars[k]<<" "<<forms[k]<<" "<<nodes[k]<<" "<<terminal[k]<<" "<<unresolved[k]<<endl;
            assert(!unresolved[k]);
        }
    }
};
int main(int argc,char**argv){
    int cap=argc==1?7:stoi(argv[1]);
    int j=0;
    while(true){
        Small w;
        if(!w.read())break;
        w.check(cap);++j;
    }
    assert(j==5);
}
