// 057zg. Read forms left by more_sweep.cpp. Use assertions.
#define KS_MORE_REPLAY
#include "more_sweep.cpp"
#include "../squared_intervals.hpp"
static int depth=1;
static Z leaves,failures;
struct Late:General {
    // Re-evaluate the size and untouched-basis inequalities after
    // inserting contacts in this branch.
    bool limits(){
        int R[V]={},D[V]={};
        int T=d.T+30-d.N;
        for(int i=0;i<V;i++)if(adj[i]){
           D[i]=__builtin_popcountll(adj[i]);
           for(Z w=adj[i];w;w&=w-1)if(adj[low(w)]&adj[i])R[i]++;
           R[i]/=2;
           if(R[i]+9>T)return false;
           D[i]=max(3,D[i]);
        }
        for(int i=0;i<V;i++)if(adj[i]){
            int k=0;
            for(Z w=adj[i];w;w&=w-1){
               int j=low(w);
               Z g=adj[i]&adj[j];
               if(g&&D[i]+D[j]+D[low(g)]>18)return false;
               if(!g&&D[i]+D[j]>15)return false;
               k+=R[j]-(g!=0);
            }
            if(R[i]+k+5>T)return false;
        }
        return true;
    }
    // Pack the graph into consecutive indices. Only required edges
    // are passed to the interval test. Missing entries need not be
    // nonorthogonal.
    bool check_final(){
        ++leaves;

        cosine::Mask matrix[31]={};
        int r=0,idx[V];
        for(int i=0;i<V;i++)if(adj[i])idx[i]=r++;
        assert(r==d.N);
        for(int i=0;i<V;i++)if(adj[i])for(Z w=adj[i];w;w&=w-1)
           matrix[idx[i]]|=cosine::bit(idx[low(w)]);
        cosine::Test ct;
        if(ct.refuted(r,matrix,depth)){++failures;return false;}
        return true;
    }
    // The branch rule is Search::search with updated limits and
    // an interval test whenever every row is blocked.
    bool test(Bits available,Bits selected){
        ++nodes;
        if(!limits() || !signs(true))return false;
        for(Bits c=available;c.any();){
            int k=c.first();c.clear(k);
            if(known[from[k]]&bit(to[k]))available.clear(k);
        }
        Bits split;
        int best=E+1;
        for(int i=0;i<rows;i++){
            if((clauses[i]&selected).any())continue;
            Bits t=clauses[i]&available;
            int len=t.count();
            if(!len)return false;
            if(len<best){best=len;split=t;if(len==1)break;}
        }
        if(!split.any())return check_final();
        while(split.any()){
            int k=split.first();split.clear(k);available.clear(k);
            link(from[k],to[k]);
            Bits child=available,used=selected;used.set(k);
            for(Bits c=child;c.any();){
                int e=c.first();c.clear(e);
                if(!possible(from[e],to[e]))child.clear(e);
            }
            bool hit=test(child,used);
            unlink(from[k],to[k]);if(hit)return true;
        }
        return false;
    }
};
static Late st;

int main(int argc,char** argv){
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc>1)depth=atoi(argv[1]);
    assert(depth>=1);
    Z count=0,left=0;
    while(f.read()){
        d={};cin>>d.same;
        for(int i=0;i<2*f.q;i++)cin>>d.h[i].both>>d.h[i].one>>d.h[i].fresh;
        for(int t=f.ordinary;t;t&=t-1){
            cin>>d.mul[low(t)];d.ah+=d.mul[low(t)]>0;
        }
        cin>>d.N>>d.T;
        assert(cin);
        ++count;
        if(st.init()!=6)continue;
        if(st.test(st.allow,{})){++left;report();}
    }
    assert(cin.eof());
    cerr<<"forms "<<count<<" leaves "<<leaves<<" interval "<<failures
        <<" unresolved "<<left<<endl;
    return left?1:0;
}
