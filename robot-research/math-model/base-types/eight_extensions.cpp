// 056bp35. Assign old supports to the outside graph.
// IDs 0..23 are singleton supports, 24..118 the possible fixed
// normals, and 120 the empty support.
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using m=unsigned;
using B=unsigned long long;
using S=__uint128_t;
inline int lo(S s){return B(s)?countr_zero(B(s)):64+countr_zero(B(s>>64));}
inline S one(int i){return S(1)<<i;}
inline int count(S s){return popcount(B(s))+popcount(B(s>>64));}
inline m bit(int i){return 1u<<i;}
#define each(i,x) for(m _##i=(x);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
m old[24],support[121],anchor[121],ban[121];
B take[121],leave[121],selected[24],all;
bool edgeD[121][121],allow1[121][24];
S compat[5][121];
int nc,nt;
bool fixed_id(int i){return 24<=i&&i<120;}

void init(){
    assert(cin>>nc>>nt);
    assert(nc==36||nc==38);
    assert(nt==93||nt==95);
    nt+=24;
    all=(B(1)<<nc)-1;
    for(m& x:old)assert(cin>>x);
    for(int t=0;t<nc;t++){
        m c;
        assert(cin>>c);
        each(j,c)selected[j]|=B(1)<<t;
    }
    for(int i=0;i<24;i++)support[i]=bit(i);
    for(int i=24;i<nt;i++)assert(cin>>support[i]>>anchor[i]);
    for(int i=24;i<nt;i++)for(int j=24;j<nt;j++)assert(cin>>edgeD[i][j]);
    for(int i=24;i<nt;i++)for(int j=0;j<24;j++)assert(cin>>allow1[i][j]);
    for(int i=0;i<=120;i++){
        take[i]=all;
        each(t,support[i]){take[i]&=~selected[t];ban[i]|=old[t];}
        if(anchor[i]){
            each(t,anchor[i])leave[i]|=selected[t];
        }else leave[i]=all;
    }

    // Pair types 0 unrelated, 1 adjacent, 2 mixed edge,
    // 3 distance two, 4 adjacent with a common outside neighbour.
    for(int i=0;i<=120;i++)for(int j=0;j<=120;j++)for(int k=0;k<5;k++){
        bool edge=k==1||k==2||k==4;
        if(fixed_id(i)&&fixed_id(j)&&(i==j||edgeD[i][j]!=edge))continue;
        if(k>=3 && (support[i]&support[j]))continue;
        if(edge){
            if(bool(support[i]&support[j])!=(k==2))continue;
            if(ban[i]&support[j])continue;
            if(fixed_id(i)&&j<24&&!allow1[i][j])continue;
            if(fixed_id(j)&&i<24&&!allow1[j][i])continue;
        }
        compat[k][i]|=one(j);
    }
}

int n;
long long calls,checks,fail,pruned;

struct Task{
    m g[7],mix[7],A,U;
    int edge[7][7],id[7];
    vector<m> valid[128];

    // Try outside selections contained in the assigned vertices.
    bool test(m done){
        ++checks;
        for(m mask:valid[done]){
            B ok=all;
            each(i,done){
                int a=id[i];
                if(mask&bit(i)){ok&=take[a];continue;}
                ok&=leave[a];
                if(!ok)break;
                each(j,mix[i]&~mask){
                    if(done&bit(j)){
                        if(j>=i)continue;
                        m z=support[a]&support[id[j]];
                        assert(has_single_bit(z));
                        ok&=selected[countr_zero(z)];
                    }else{
                        // Every possible old third member must be hit.
                        each(z,support[a])ok&=selected[z];
                    }
                }
            }
            if(ok)return true;
        }
        return false;
    }

    void go(m done,S* opts){
        ++calls;
        if((A&~done)==0&&test(done)){++pruned;return;}
        if(done==U){
            ++fail;
            cout<<n;
            for(int i=0;i<n;++i)cout<<' '<<g[i];
            for(int i=0;i<n;++i)cout<<' '<<id[i];
            cout<<'\n';
            return;
        }
        // Branch ordering favours small lists, anchors and mixed edges.
        int best=1000,u=-1;
        each(i,U^done){
            int t=count(opts[i]);
            if(t<=3)t-=100;
            if(A&bit(i))t-=100;
            if(mix[i])t-=30;
            if(t<best){best=t;u=i;}
        }
        assert(u>=0);
        m w=done|bit(u);
        for(S o=opts[u];o;o&=o-1){
            int v=id[u]=lo(o);
            S next[7];
            bool ok=true;
            each(i,U^w)if(!(next[i]=opts[i]&compat[edge[u][i]][v])){ok=false;break;}
            if(ok)go(w,next);
        }
    }

    void run(){
        U=bit(n)-1;
        for(int i=0;i<n;i++)assert(cin>>g[i]);
        for(int i=0;i<n;i++)assert(cin>>mix[i]);
        assert(cin>>A);
        S opts[7]{};
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++){
                bool adj=g[i]>>j&1,related=g[i]&g[j];
                edge[i][j]=related?(adj?4:3):(mix[i]>>j&1)?2:adj?1:0;
            }
            for(int a=0;a<=120;a++){
                if(nt<=a&&a<120)continue;
                if(bool(anchor[a])!=bool(A&bit(i)))continue;
                if(popcount(g[i])+popcount(support[a])<3)continue;
                if(popcount(mix[i])+2*bool(anchor[a])>popcount(support[a]))continue;
                opts[i]|=one(a);
            }
        }
        for(m done=0;done<=U;done++)if(!(A&~done)){
            bool ready=true;
            each(i,U^done)if(mix[i]&~done)ready=false;
            if(!ready)continue;
            for(m mask=done;;mask=(mask-1)&done){
                bool ok=true;
                each(i,mask)if(g[i]&mask){ok=false;break;}
                if(ok)each(i,U^mask)each(j,g[i]&~mask)
                    if((g[i]&g[j])&&!(g[i]&g[j]&mask))ok=false;
                if(ok)valid[done].push_back(mask);
                if(!mask)break;
            }
        }
        go(0,opts);
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    int cnt=0;
    while(cin>>n&&n){
        assert(1<=n&&n<=7);
        ++cnt;
        Task t;
        t.run();
    }
    assert(cin&&n==0&&cnt==6705);
    cerr<<cnt<<' '<<calls<<' '<<checks<<' '<<pruned<<' '<<fail<<'\n';
}
