// 056bp37. Assign supports for up to ten new rays after a fixed configuration.
// The first nold IDs are singleton supports, IDs above nold
// are in D. In KS_MOVING mode only the D rays with at least
// two fixed supporters are initially fixed in position.
// At vertices incident with no mixed edge, ID nold is the empty support.
// At a mixed edge ID nold may abbreviate an unspecified singleton
// belonging to no outside triangle. Expand it before reporting failure.
#include "../squared_intervals.hpp"
#include <bit>
#include <bitset>
#include <ctime>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using m=unsigned;
#ifdef KS_MOVING
using B=bitset<192>;
bool any_colour(B b){return b.any();}
#else
using B=unsigned long long;
bool any_colour(B b){return b;}
#endif

// 056bp42 has more old ray graphs. Read a modulus along with
// each old configuration in this mode. The arithmetic bound below
// holds unchanged with 18000 as the upper bound for P.
#ifdef KS_DENSE_NINE
#ifdef KS_MOVING
constexpr int Labels=288;
m freeOld;
using Orbit=bitset<384>;
Orbit unchanged[Labels],smaller[Labels];
#else
constexpr int Labels=224;
#endif
int P;
#else
constexpr int Labels=160;
constexpr int P=16007;
#endif
using S=bitset<Labels>;
inline int lo(const S& s){return int(s._Find_first());}
inline S one(int i){return S{}.set(i);}
inline int count(const S& s){return s.count();}
inline m bit(int i){return 1u<<i;}
#define each(i,x) for(m _##i=(x);_##i;_##i&=_##i-1)if(int i=countr_zero(_##i);true)
m old[27],support[Labels],anchor[Labels],ban[Labels],force[Labels];
B take[Labels],leave[Labels],selected[27],all;
bool edgeD[Labels][Labels];
S compat[5][Labels];
int nold,nc,nt,caseId;
bool fixed_id(int i){
#ifdef KS_MOVING
    return i>nold&&popcount(support[i]&~freeOld)>=2;
#else
    return i>nold;
#endif
}

// Reduce the metric and coordinates modulo P. Signed remainders can
// appear in these operations. Every product or accumulated sum is
// bounded in magnitude by 3*P*P, within signed 32-bit range.
int G[3],W[3];
struct XYZ{
    int x,y,z;
    bool ok()const{return x||y||z;}
    bool per(const XYZ& v)const{
        return (G[0]*((x*v.x)%P)+G[1]*((y*v.y)%P)+G[2]*((z*v.z)%P))%P==0;
    }
    XYZ norm(const XYZ& v)const{
        return {W[0]*((y*v.z-z*v.y)%P)%P,W[1]*((z*v.x-x*v.z)%P)%P,
                W[2]*((x*v.y-y*v.x)%P)%P};
    }
};
XYZ field[Labels];
S supports(m z){
    S u=one(nold)|S(z);
    if(!has_single_bit(z)&&z)for(int j=nold+1;j<nt;j++)if(!(support[j]&~z))u.set(j);
    return u;
}

S canonical;
void init(){
    int e;
    assert(cin>>caseId>>nold>>nc>>nt>>e);
#ifdef KS_DENSE_NINE
    assert(cin>>P&&P>0&&P<18000);
#endif
#ifdef KS_MOVING
    assert(cin>>freeOld);
    assert(nc<=192);
#else
    assert(nc<=64);
#endif
    assert(nold>=21&&nold<=26);
    nt+=nold+1;
    assert(nt<Labels);
#ifdef KS_MOVING
    all=(~B(0))>>(192-nc);
#else
    all=nc==64?~B(0):(B(1)<<nc)-1;
#endif
    for(int i=0;i<nold;i++)assert(cin>>old[i]);
    for(int t=0;t<nc;t++){
        m c;
        assert(cin>>c);
        each(j,c)selected[j]|=B(1)<<t;
    }
    for(int i=0;i<nold;i++)support[i]=bit(i);
    for(int i=nold+1;i<nt;i++){assert(cin>>support[i]);}
    for(int k=0;k<e;k++){
        int i,j;assert(cin>>i>>j);
        edgeD[i][j]=edgeD[j][i]=true;
        force[i]|=support[j];force[j]|=support[i];
    }
#ifdef KS_MOVING
    for(int i=nold+1;i<nt;i++)force[i]&=~freeOld;
#endif
    for(int& v:G)assert(cin>>v&&0<=v&&v<P);
    for(int j=0;j<3;j++)W[j]=G[(j+1)%3]*G[(j+2)%3]%P;
    for(int i=0;i<nt;i++)if(i!=nold){
        auto& x=field[i];assert(cin>>x.x>>x.y>>x.z);
        for(int v:{x.x,x.y,x.z})assert(0<=v&&v<P);
    }
    for(int i=0;i<nt;i++){
        int a;assert(cin>>a);if(a)canonical.set(i);
        take[i]=leave[i]=all;
        each(t,support[i]){
            take[i]&=~selected[t];ban[i]|=old[t];
            each(u,old[t]&support[i]){
                anchor[i]|=bit(t)|bit(u);
                leave[i]&=selected[t]|selected[u];
            }
        }
    }
#ifdef KS_MOVING
    int autos;assert(cin>>autos&&autos<=384);
    for(int k=0;k<autos;k++)for(int j=0;j<nt;j++){
        int v;assert(cin>>v&&0<=v&&v<nt);
        if(v==j)unchanged[j].set(k);
        if(v<j)smaller[j].set(k);
    }
#endif
    // Pair types 0 unrelated, 1 adjacent, 2 mixed edge, 3 distance
    // two, 4 adjacent with a common outside neighbour. If force[i]
    // contains j then the normal to i and old ray j is already in D.
    for(int i=0;i<nt;i++)for(int j=0;j<nt;j++)for(int k=0;k<5;k++){
        bool edge=k==1||k==2||k==4;
        if(fixed_id(i)&&fixed_id(j)&&(i==j||edgeD[i][j]!=edge))continue;
#ifdef KS_MOVING
        if(popcount(support[i]&support[j])>1)continue;
#endif
        if(k>=3 && (support[i]&support[j]))continue;
        if(edge){
            if(i!=nold&&j!=nold&&bool(support[i]&support[j])!=(k==2))continue;
            if(ban[i]&support[j])continue;
            if(j<nold&&(force[i]&bit(j)))continue;
            if(i<nold&&(force[j]&bit(i)))continue;
        }
        compat[k][i].set(j);
    }
}

int n;
long long calls,checks,fail,pruned,terminals,deep;

#ifdef KS_DENSE_NINE
// The quick colour test may use just a sample of the old
// colourings. At a full assignment also try all independent
// transversals, with no restriction on the old part.
struct CompleteCheck{
    vector<m> triples;
    const m* g;
    explicit CompleteCheck(int n,const m* graph):g(graph){
        for(int i=0;i<n;++i)each(j,g[i]&(bit(i)-1))
            each(k,g[i]&g[j]&(bit(j)-1))triples.push_back(bit(i)|bit(j)|bit(k));
    }
    bool colour(m chosen=0,m forbidden=0)const{
        int least=4;
        m slots=0;
        for(m t:triples)if(!(t&chosen)){
            m a=t&~forbidden;
            if(!a)return false;
            if(popcount(a)<least){least=popcount(a);slots=a;}
        }
        if(!slots)return true;
        each(j,slots)if(colour(chosen|bit(j),forbidden|g[j]))return true;
        return false;
    }
};
#endif

struct Task{
    m g[10],mix[10],A,U;
    int edge[10][10],id[10];
    vector<m> valid[1024];

    // Try outside selections contained in the assigned vertices.
    B colours(m done,m mask){
        B ok=all;
        each(i,done){
            int a=id[i];
            if(mask&bit(i)){ok&=take[a];continue;}
            ok&=leave[a];
            if(!any_colour(ok))break;
            each(j,mix[i]&~mask){
                if(done&bit(j)){
                    if(j>=i)continue;
                    m z=support[a]&support[id[j]];
                    if(!z){ok=0;break;}
                    assert(has_single_bit(z));
                    ok&=selected[countr_zero(z)];
                }else{
                    // Every possible old third member must be hit.
                    if(!support[a]){ok=0;break;}
                    each(z,support[a])ok&=selected[z];
                }
            }
        }
        return ok;
    }
    bool test(m done){
        ++checks;
        for(m mask:valid[done])if(any_colour(colours(done,mask)))return true;
        return false;
    }
    // Try one additional outside vertex i selected at one. Only the
    // requirement that its support avoids the old selection depends
    // on its unknown ID. Remove every option with a successful colour.
    bool forward(m done,S *opts){
        each(i,U^done){
            m w=done|bit(i);
            if(A&~w)continue;
            B reach=0;
            for(m mask:valid[w])if(mask&bit(i))reach|=colours(done,mask);
            if(!any_colour(reach))continue;
            auto& o=opts[i];
            for(int t=lo(o);t<nt;t=o._Find_next(t))if(any_colour(take[t]&reach))o.reset(t);
            if(o.none())return false;
        }
        return true;
    }

    // Project any vertex determined by an assigned support or two projected neighbours.
#ifdef KS_MOVING
#include "moving_supports.hpp"
#else
    bool extend(m done,S *opts){
        XYZ h[10];
        m known=0;
        each(i,done)if(fixed_id(id[i])){h[i]=field[id[i]];known|=bit(i);}
        bool change=true;
        while(change){
            change=false;
            each(i,U^known){
                int s=(done&bit(i))&&id[i]<nold?id[i]:-1;
                m z=g[i]&known;
                if(!z)continue;
                int a=countr_zero(z);
                z&=z-1;
                if(s==-1&&!z)continue;
                XYZ x=s!=-1?h[a].norm(field[s]):h[a].norm(h[countr_zero(z)]);
                if(!x.ok())continue;
                each(j,z)if(!x.per(h[j]))return false;
                h[i]=x;
                known|=bit(i);
                change=true;
                if((done&bit(i))&&(!mix[i]||id[i]!=nold))continue;
                m p=0;
                for(int j=0;j<nold;j++)if(x.per(field[j]))p|=bit(j);
                if(!(done&bit(i))&&(opts[i]&=supports(p)).none())return false;
                if(mix[i]&&!p)return false;
            }
        }
        return true;
    }

#endif
    void go(m done,S* opts){
        ++calls;
        if((A&~done)==0&&test(done)){++pruned;return;}
        if(done==U){
            m hidden=0;
            each(i,U)if(id[i]==nold&&mix[i])hidden|=bit(i);
            // The test above requires every mixed edge with a hidden
            // singleton to be hit outside. If unresolved, enumerate all
            // compatible old labels and restore the old-colour test.
            if(hidden){
                S input[10]={};
                each(i,hidden){
                    S o=bit(nold)-1;
                    each(j,U^hidden)o&=compat[edge[i][j]][id[j]];
                    if((input[i]=o).none())return;
                }
                if(extend(U^hidden,input))go(U^hidden,input);
                each(i,hidden)id[i]=nold;
                return;
            }

            // Restore the entire candidate graph. At this point no
            // singleton is hidden and every old neighbour is specified.
            ++terminals;
            assert(nold+n<=31);
            m combined[31]{};
            for(int i=0;i<nold;i++)combined[i]=old[i];
            for(int i=0;i<n;i++){
                m r=support[id[i]];
                combined[nold+i]=(g[i]<<nold)|r;
                each(j,r)combined[j]|=bit(nold+i);
            }
#ifdef KS_DENSE_NINE
            if(CompleteCheck(nold+n,combined).colour())return;
#endif
            static cosine::Test check;
            if(check.refuted(nold+n,combined))return;
            ++deep;
            if(check.refuted(nold+n,combined,16))return;
            ++fail;
            cout<<n;
            for(int i=0;i<n;++i)cout<<' '<<g[i];
            for(int i=0;i<n;++i)cout<<' '<<id[i];
            cout<<'\n';
            return;
        }
        if(!forward(done,opts))return;
        // Branch ordering favours small lists, anchors and mixed edges.
        int best=1000,u=-1;
        each(i,U^done){
            int t=count(opts[i]);
            t=2*t-popcount(g[i]);
            if(t<=6)t-=100;
            if(A&bit(i))t-=100;
            if(mix[i])t-=30;
            if(t<best){best=t;u=i;}
        }
        assert(u>=0);
        m w=done|bit(u);
#ifdef KS_MOVING
        // The stabilizer of the earlier labels acts on admissible
        // counterexamples. Retain the least new label in each orbit.
        Orbit aut=unchanged[nold];
        each(i,done)aut&=unchanged[id[i]];
#endif
        for(int v=lo(opts[u]);v<nt;v=opts[u]._Find_next(v)){
#ifdef KS_MOVING
            if((aut&smaller[v]).any())continue;
#endif
            id[u]=v;
            S next[10];
            bool ok=true;
            each(i,U^w)if((next[i]=opts[i]&compat[edge[u][i]][v]).none()){ok=false;break;}
            if(ok&&extend(w,next))go(w,next);
        }
    }

    void run(){
        U=bit(n)-1;
        for(int i=0;i<n;i++)assert(cin>>g[i]);
        for(int i=0;i<n;i++)assert(cin>>mix[i]);
        assert(cin>>A);
        S opts[10]{};
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++){
                bool adj=g[i]>>j&1,related=g[i]&g[j];
                edge[i][j]=related?(adj?4:3):(mix[i]>>j&1)?2:adj?1:0;
            }
            for(int a=0;a<nt;a++){
                if(bool(anchor[a])!=bool(A&bit(i)))continue;
                if(popcount(g[i])+popcount(support[a])<3)continue;
                if(popcount(mix[i])+popcount(anchor[a])>popcount(support[a]))continue;
                opts[i]|=one(a);
            }
        }
        for(int i=0;i<n;++i)if(popcount(mix[i])==1){
            bool plain=true;
            each(j,g[i])if(g[i]&g[j])plain=false;
            if(plain&&(opts[i]&S(bit(nold)-1)).any())opts[i]=(opts[i]&~S(bit(nold)-1))|one(nold);
        }
        // Mandatory D rays must have at least one currently
        // possible partner in D at each edge to another such ray.
        m mandatory=A;
        for(int i=0;i<n;i++)if(popcount(g[i])<2||popcount(mix[i])>=2)mandatory|=bit(i);
        each(i,mandatory){
            for(int t=lo(opts[i]);t<nt;t=opts[i]._Find_next(t)){
                bool pass=true;
                each(j,g[i]&mandatory)if((opts[j]&compat[edge[i][j]][t]).none()){pass=false;break;}
                if(!pass)opts[i].reset(t);
            }
            if(opts[i].none())return;
        }
        // For each partial support assignment with every mixed edge
        // touched, enumerate the outside subsets that hit all triangles.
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
        // One specified vertex may take an orbit representative.
        int target=0;
        for(int i=1;i<n;i++)if(count(opts[i])<count(opts[target]))target=i;
#ifndef KS_MOVING
        opts[target]&=canonical;
#endif
        go(0,opts);
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    int cnt=0;
    while(cin>>n&&n){
        assert(1<=n&&n<=10);
        ++cnt;
        Task t;
        t.run();
        if(cnt%50000==0)cerr<<cnt<<' '<<calls<<' '<<checks<<' '<<pruned<<' '<<terminals<<' '<<deep<<' '<<fail<<' '<<double(clock())/CLOCKS_PER_SEC<<'\n';
    }
    assert(cin&&n==0);
    cerr<<cnt<<' '<<calls<<' '<<checks<<' '<<pruned<<' '<<terminals<<' '<<deep<<' '<<fail<<' '<<double(clock())/CLOCKS_PER_SEC<<'\n';
    if(nold==21)assert(cnt==349434);
#ifndef KS_REPORT
    assert(!fail);
#endif
}
