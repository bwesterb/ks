// 107g. The driver prepares orders.hpp from 107.
#include "orders.hpp"
#include <set>
struct Routes {
    const Problem &g;
    Mask K;
    bool bip(Mask todo,int a=-1,int b=-1)const{
        Mask side[2]{};
        while(todo){
            Mask f=todo&-todo;
            side[0]|=f;
            todo^=f;
            for(int j=0;f;j^=1){
                Mask adj=0;
                for(Mask u=f;u;u&=u-1){
                    int i=first(u);
                    Mask s=g.nbr[i];
                    if(i==a)s^=bit(b);
                    if(i==b)s^=bit(a);
                    adj|=s;
                }
                if(adj&side[j])return false;
                f=todo&adj;
                todo^=f;
                side[j^1]|=f;
            }
        }
        return true;
    }
    array<int,3> count(bool one_double){
        assert(!bip(K));
        Mask I=0;
        for(Mask u=K;u;u&=u-1){
            int i=first(u);
            if(bip(K^bit(i))){
                assert(g.mult[i]>=2);
                I|=bit(i);
            }
        }
        int e=0;
        for(Mask u=I;u;u&=u-1){
            int i=first(u);
            for(Mask v=I&g.nbr[i]&(bit(i)-1);v;v&=v-1){
                int j=first(v);
                if(bip(K,i,j)){
                    assert(g.at[i]&g.at[j]);
                    e++;
                }
            }
        }
        int l=popcount(I),p=l-e;
        assert(l>0&&p>=0&&l+2*p<=g.t-one_double&&l+4*p<=popcount(K));
        return {l,e,p};
    }
};
int main(){
    string w;
    while(cin>>w){
        Problem g(w);
        if(*min_element(g.degree,g.degree+g.n)<3)continue;
        if(g.n!=31&&(*min_element(g.mult,g.mult+g.n)<1
           ||*max_element(g.mult,g.mult+g.n)>2))continue;
        if(g.selection(bit(g.t)-1,g.all))continue;
        int all=0,applicable=0;
        set<pair<int,Mask>> exact,near;
        auto visit=[&](){
            ++all;
            Mask holes=g.all^(g.group[0]|g.group[1]|g.group[2]);
            bool found=false;
            for(Mask v=holes;v;v&=v-1)for(Mask C:g.group){
                int i=first(v);
                Mask D=bit(i)|C;
                bool ok=true;
                int twice=0;
                for(int j=0;j<g.t;++j){
                    int t=popcount(g.tri[j]&D);
                    if(!t){ok=false;break;}
                    twice+=t==2;
                }
                if(ok&&!twice){found=true;exact.emplace(i,C);}
                if(ok&&twice==1)near.emplace(i,C);
            }
            applicable+=found;
            return false;
        };
        g.holes(false,visit);
        int hist[9]{},largest=0;
        bool one_double=exact.empty();
        if(all&&one_double)assert(g.n<=30&&!near.empty());
        for(auto [i,C]:one_double?near:exact){
            auto [l,e,p]=Routes{g,g.all^bit(i)^C}.count(one_double);
            ++hist[p];
            largest=max(largest,l);
        }
        cout<<w<<" "<<g.n<<" "<<g.t<<" "<<g.m<<" "<<all<<" "<<applicable<<" "<<largest;
        for(int p:hist)cout<<" "<<p;
        cout<<"\n";
    }
}
