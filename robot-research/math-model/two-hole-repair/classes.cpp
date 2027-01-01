// 107i. Compare one-failure label classes and arbitrary one-failure selections.
#include "orders.hpp"
struct Tests {
    const Problem &g;
    long long total[2]{},missing[2]{},loose[2]{},k=0,two=0;
    int outside(Mask S) const {
        Mask todo=g.all^S;
        while(true){
            auto old=todo;
            for(Mask u=todo;u;u&=u-1){
                int i=first(u);
                if(popcount(g.nbr[i]&~todo)>=2)todo^=bit(i);
            }
            if(old==todo)return popcount(todo);
        }
    }
    bool check(int type,Mask S){
        ++total[type];
        int m=outside(S);
        missing[type]+=m>0;
        loose[type]+=m==3;
        return m==0;
    }
    void one(Mask need,Mask choices,Mask selected){
        if(!need){check(0,selected);return;}
        Mask opts=g.all;
        for(Mask r=need;r;r&=r-1){
            auto v=g.tri[first(r)]&choices;
            if(!v)return;
            if(popcount(v)<popcount(opts))opts=v;
        }
        for(Mask v=opts;v;v&=v-1){
            int i=first(v);
            one(need&~g.at[i],choices&~g.nbr[i],selected|bit(i));
        }
    }
    bool visit(){
        ++k;
        int n=0;
        for(auto S:g.group){
            Mask at=0;
            for(Mask r=S;r;r&=r-1)at|=g.at[first(r)];
            if(popcount(at)==g.t-1)n+=check(1,S);
        }
        two+=n>=2;
        return false;
    }
};
int main(){
    string w;
    while(cin>>w){
        Problem g(w);
        if(*min_element(g.degree,g.degree+g.n)<3)continue;
        if(g.n!=31&&(*min_element(g.mult,g.mult+g.n)<1
           ||*max_element(g.mult,g.mult+g.n)>2||g.t>14))continue;
        if(g.selection(bit(g.t)-1,g.all))continue;
        Tests t{g};
        for(int i=0;i<g.t;++i)t.one((bit(g.t)-1)^bit(i),g.all^g.tri[i],0);
        auto visit=[&](){return t.visit();};
        g.holes(false,visit);
        cout<<g.n<<" "<<g.t<<" "<<t.k<<" "<<t.two;
        for(int i=0;i<2;++i)cout<<" "<<t.total[i]<<" "<<t.missing[i]<<" "<<t.loose[i];
        cout<<"\n";
    }
}
