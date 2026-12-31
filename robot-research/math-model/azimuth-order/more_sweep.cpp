// 057zg. Multiplicities one to five. Read more_orders.py.
// Output the remaining forms on stdout for the additional checks.
#include <cstdlib>
#include <cstring>
#define KS_NO_SWEEP_MAIN
#define KS_ELEVEN_HORIZONTALS
#include "shared_sweep.cpp"

// The q paired groups are specified by (size, gap). The gap counts
// the following singleton groups. Position k has quadrant k modulo 4.
// The two normals of pair j are numbered 2*j, 2*j+1.
struct Residues {
    int t[15],rid[15],pair[15],q,ng;
    int start[5],size[5],id[5];
    int repeated,ordinary,anchors[10];
    bool read(){
        if(!(cin>>q))return false;
        assert(q>=1&&q<=5);
        int k=0;
        ng=0;repeated=ordinary=0;
        fill_n(anchors,10,0);
        for(int i=0;i<q;i++){
           int gap;cin>>size[i]>>gap;
           assert(cin&&size[i]>=0&&size[i]<=5&&gap>=0&&k+size[i]+gap<=15);
           start[i]=k;id[i]=ng;
           if(size[i]==5)repeated|=1<<(k+4);
           for(int j=0;j<size[i];++j){
              pair[k]=2*i+j%2;anchors[pair[k]]|=1<<k;rid[k]=ng;k++;
           }
           ng++;
           for(int j=0;j<gap;j++){
              ordinary|=1<<k;pair[k]=-1;rid[k]=ng++;k++;
           }
        }
        assert(k==15);
        for(int& i:t){cin>>i;assert(cin&&i>=0&&i<15);}
        return true;
    }
};
static int cnt(int x){return __builtin_popcount(x);}
// Both and one are masks on the 15 positions. Both gives one side
// joining two anchors. One lists anchors each gaining a fresh mate.
// Fresh counts sides with neither option among the anchors.
struct Line {
    int both,one,fresh;
    int count()const{return (both!=0)+cnt(one)+fresh;}
    int newrays()const{return cnt(one)+2*fresh;}
};
struct Plan{
    int same;
    Line h[10];
    int mul[15];
    int N,T,ah;
};

static Residues f;
static Plan d;
struct General: Extended {
    Option opts[16];
    int horizontal(int p){return p<2?X+1+p:H+p-2;}
    void add(int y,int k,int r,int a=-1,int b=-1,int z=-1){
        if(a<0)a=m++;
        if(b<0)b=m++;
        quadrant[a]=k;quadrant[b]=(k+2)%4;
        residue[a]=residue[b]=r;
        assert(ns<16);
        opts[ns++]={y,a,b,z};
        triple(a,b,y);
    }
    void sort_all(){
        static Bits tmp[16000];
        static int length[16000];
        int offset[E+2]={};
        for(int i=0;i<rows;i++){
            int n=length[i]=clauses[i].count();
            offset[n+1]++;
        }
        for(int i=1;i<E+2;i++)offset[i]+=offset[i-1];
        for(int i=0;i<rows;i++)tmp[offset[length[i]]++]=clauses[i];
        copy_n(tmp,rows,clauses);
    }

    Z possible_mask[32];
    // Each partial selection carries the possible blocking edges.
    // We only need a subset of the selections for a contradiction.
    // Stopping row collection at a fixed cap is safe.
    bool addstep(int t,int x,Z hor,Z sel,Bits c){
        if(adj[x]&(hor|sel))return true;
        Z a=possible_mask[x]&sel;
        for(;a;a&=a-1){
            int b=low(a);
            c.set(x<b?index[x][b]:index[b][x]);
        }
        return choices(t+1,hor,sel|bit(x),c);
    }
    // hor records one selected horizontal per pair at X=0.
    // hor=0 means X=1. Options below nh already have their value
    // determined after the first five triples.
    bool choices(int t,Z hor,Z sel,Bits c){
        if(rows>=15990)return true;
        if(t==5+ns){
           if(!c.any())return false;
           clauses[rows++]=c;
           return true;
        }
        if(t<5){
            for(int j=0;j<3;j++)
               if(!addstep(t,base[3*t+j],hor,sel,c))return false;
            return true;
        }
        auto& o=opts[t-5];
        bool met=hor==0?(sel&(bit(o.a)|bit(o.b))):
             o.z>=0?!(sel&bit(o.z)):((hor&bit(o.y))||(sel&(bit(o.a)|bit(o.b))));
        if(met)return choices(t+1,hor,sel,c);
        for(int i:{o.a,o.b})if(i>=nh){
           if(!addstep(t,i,hor,sel,c))return false;
        }
        return true;
    }
    State prepared;
    bool solve(){
        if(f.q!=3)return begin();
        ++nodes;
        return recurse(prepared,allow,{},0);
    }
    bool units(){
        // Insert every initially compulsory contact, updating the
        // signs and allowed edges. Keep that common prefix for the
        // colourings and for every later branch.
        for(int p:{0,1})copy_n(initial[p],V,prepared.v[p]);
        for(int i=0;i<m;i++)for(Z t=adj[i]&(bit(m)-bit(i+1));t;t&=t-1)
            if(!middle(prepared,allow,i,low(t)))return false;
        Bits forced;
        bool repeat=true;
        while(repeat){
            repeat=false;
            int dest=0;
            for(int i=0;i<rows;i++){
                if((clauses[i]&forced).any())continue;
                Bits b=clauses[i]&allow;
                int n=b.count();
                if(!n)return false;
                if(n>1){clauses[dest++]=b;continue;}
                int k=b.first(),u=from[k],v=to[k];
                forced.set(k);allow.clear(k);
                link(u,v);
                if(!middle(prepared,allow,u,v)||!ending(prepared,allow,u,v)
                    ||!ending(prepared,allow,v,u))return false;
                repeat=true;
            }
            rows=dest;
        }
        if(!forced.any())return true;
        for(int i=0;i<edges;i++)if(!(allow.data[i/64]&bit(i%64))){
            int x=from[i],y=to[i];
            possible_mask[x]&=~bit(y);possible_mask[y]&=~bit(x);
        }
        return true;
    }
    bool probe(){
        for(int i=0;i<1<<f.q;++i){
            Z hor=0;
            for(int j=0;j<f.q;j++)hor|=bit(horizontal(2*j+(i>>j&1)));
            if(!choices(0,hor,0,{}))return false;
        }
        sort_all();
        return solve();
    }
    // Required cycle from 051n. Cut each moving-to-moving path once
    // using all possible splittings of the stationary groups between.
    bool cycle(){
        int start[20],end[20],list[21],num=0;
        for(int i=0;i<15;i++)if(f.pair[i]<0){
            start[f.rid[i]]=i;end[f.rid[i]]=i+1;
        }
        for(int i=0;i<f.q;i++){
            start[f.id[i]]=f.start[i];end[f.id[i]]=f.start[i]+f.size[i];
        }
        Z in[20]={},out[20]={};
        for(int i=0;i<m;i++){
            int a=residue[i];
            if(quadrant[i]==start[a]%4)in[a]|=bit(i);
            if(quadrant[i]==(end[a]+3)%4)out[a]|=bit(i);
        }
        for(int i=0;i<f.ng;i++)if((end[i]-start[i])%4)list[num++]=i;
        if(num<2)return true;
        list[num]=list[0]+f.ng;
        for(int i=0;i<num;i++){
            int a=list[i],b=list[i+1],w=b-a-1;
            for(int subset=0;subset<1<<w;subset++){
                int mark=1+2*subset;
                Bits clause;bool met=false;
                for(int l=0;l<=w&&!met;l++)if(mark>>l&1){
                    int g=(a+l)%f.ng;
                    for(int t=l+1;t<=w+1&&!met;t++)if(!(mark>>t&1)){
                        int u=(a+t)%f.ng;
                        for(Z x=out[g];x&&!met;x&=x-1){
                            int v=low(x);
                            if(adj[v]&in[u]){met=true;break;}
                            for(Z y=in[u];y;y&=y-1){
                                int s=low(y),k=v<s?index[v][s]:index[s][v];
                                if(k>=0)clause.set(k);
                            }
                        }
                    }
                }
                if(met)continue;
                if(!clause.any())return false;
                assert(rows<16000);clauses[rows++]=clause;
            }
        }
        return true;
    }
    // Return the stage at which a form is refuted, or 6 if it
    // still needs the checks in more_intervals.cpp.
    int init(){
        for(int i=0;i<V;i++){
            residue[i]=quadrant[i]=0;adj[i]=initial[0][i]=initial[1][i]=0;
        }
        nodes=0;allow={};edges=rows=0;
        ns=0;m=0;h=2*f.q-2;
        for(int i=0;i<f.q;i++){
            int u=horizontal(2*i),v=horizontal(2*i+1);
            triple(X,u,v);
            int k=f.start[i];
            quadrant[u]=(k+1)%4;quadrant[v]=k%4;
            residue[u]=residue[v]=f.id[i];
        }
        for(int i=0;i<15;i++){
            int a=map[i]=d.same>>i&1?map[i-4]:m++;
            quadrant[a]=i%4;residue[a]=f.rid[i];
            if(f.pair[i]>=0)link(a,horizontal(f.pair[i]));
        }
        nh=m;
        for(int j=0;j<15;j++)base[j]=map[f.t[j]];
        for(int j=0;j<5;j++)triple(base[3*j],base[3*j+1],base[3*j+2]);
        for(int i=0;i<2*f.q;i++){
            auto l=d.h[i];int y=horizontal(i),r=f.id[i/2];
            if(l.both){
                int a=low(l.both);
                add(y,a%4,r,map[a],map[a+2]);
            }
            for(int j=l.one;j;j&=j-1){
                int a=low(j);
                add(y,a%4,r,map[a]);
            }
            for(int j=0;j<l.fresh;j++)add(y,(f.start[i/2]+i%2)%4,r);
        }
        for(int t=f.ordinary;t;t&=t-1){
            int i=low(t);if(!d.mul[i])continue;
            int y=H+h++;
            quadrant[y]=(i+1)%4;residue[y]=f.rid[i];
            link(X,y);link(y,map[i]);
            for(int j=0;j<d.mul[i];j++)add(y,i%4,f.rid[i],-1,-1,map[i]);
        }
        assert(m+3+h==d.N && ns+5+f.q==d.T&&H+h<=X);
        int tri=0;
        for(int i=0;i<V;i++)if(adj[i])for(int j=0;j<i;j++)if(adj[j]){
            Z g=adj[i]&adj[j];if(g&(g-1))return 1;
            if(g&&(adj[i]&bit(j)))tri++;
        }
        if(tri!=3*d.T)return 1;
        // R counts occurrences, D bounds the degree from below,
        // K counts bases away from the ray meeting a neighbour.
        int R[V]={},D[V]={},K[V]={};
        int T=d.T+30-d.N;
        for(int i=0;i<V;i++)if(adj[i]){
           D[i]=__builtin_popcountll(adj[i]);
           for(Z w=adj[i];w;w&=w-1)if(adj[low(w)]&adj[i])R[i]++;
           R[i]/=2;
           if(R[i]+9>T)return 1;
           D[i]=max(3,D[i]);
        }
        for(int i=0;i<V;i++)if(adj[i]){
            int k=0;
            for(Z w=adj[i];w;w&=w-1){
               int j=low(w);
               Z g=adj[i]&adj[j];
               if(g&&D[i]+D[j]+D[low(g)]>18)return 1;
               if(!g&&D[i]+D[j]>15)return 1;
               k+=R[j]-(g!=0);
            }
            K[i]=k;
            if(R[i]+k+5>T)return 1;
        }
        initial_signs();fill_n(possible_mask,m,0);
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            index[i][j]=-1;
            if(D[i]+D[j]>15||R[i]+R[j]+max(K[i],K[j])+5>T)continue;
            if(residue[i]==residue[j]||(initial[0][i]&bit(j))||!possible(i,j))continue;
            assert(edges<E);
            index[i][j]=edges;
            from[edges]=i;
            to[edges]=j;
            allow.set(edges++);possible_mask[i]|=bit(j);possible_mask[j]|=bit(i);
        }
        // With all 30 rays accounted for there can be no dropped
        // side. Impose the necessary extra neighbours of active rays.
        if(d.N==30){
            for(int i=0;i<m;i++)if(__builtin_popcountll(adj[i])==2*R[i]){
               int z=0;
               for(Z t=adj[i];t;t&=t-1)z+=R[low(t)]>=2;
               if(R[i]>1&&z>=2)continue;
               Bits c;
               for(int j=0;j<m;j++)if(i!=j){
                   int k=i<j?index[i][j]:index[j][i];
                   if(k>=0)c.set(k);
               }
               if(!c.any())return 2;
               clauses[rows++]=c;
            }
        }

        if(!cycle())return 2;
        // The large q=3 run also fixes the common forced contacts
        // once before constructing selections.
        if(f.q==3&&!units())return 2;
        if(!solve())return 2;
        // A dropped side needs at least two rays if we retained no
        // unpaired horizontal. Try X=1 as well when none was dropped.
        bool one=d.N==30||(d.N==29&&!d.ah);
        if(!probe())return 3;
        if(one){
            if(!choices(0,0,0,{}))return 4;
            sort_all();
            if(!solve())return 4;
        }
        if(!search(allow,{},true))return 5;
        return 6;
    }
};
void report(){
       cout<<f.q;
       for(int i=0;i<f.q;i++){
          int b=i+1==f.q?15:f.start[i+1];
          cout<<" "<<f.size[i]<<" "<<b-f.start[i]-f.size[i];
       }
       for(int v:f.t)cout<<" "<<v;
       cout<<" "<<d.same;
       for(int i=0;i<2*f.q;i++)cout<<" "<<d.h[i].both<<" "<<d.h[i].one<<" "<<d.h[i].fresh;
       for(int t=f.ordinary;t;t&=t-1)cout<<" "<<d.mul[low(t)];
       cout<<" "<<d.N<<" "<<d.T<<endl;
}

#ifndef KS_MORE_REPLAY
static General st;
static Z forms[6][3],stages[6][7],nodes[6];
static void handle(){
    ++forms[f.q][cnt(d.same)];
    int code=st.init();
    nodes[f.q]+=st.nodes;
    ++stages[f.q][code];
    if(code==6)report();
}
// Distribute retained sides at the unpaired horizontals.
void singles(int i,int n,int t,int md,int mr,int nh){
   if(n>30||nh>11-2*f.q)return;
   if(t+30-n<max(12,9+f.q))return;
   if(md>11||mr>t+30-n-9)return;
   if(!i){
      if(n<23||md>n-19||mr>t-9)return;
      // Two repetitions need at least six horizontals by 051q,r.
      if(f.q==2&&cnt(d.same)==2&&nh<=1)return;
      d.N=n;d.T=t;d.ah=nh;
      handle();return;
   }
   int x=__builtin_ctz(i);
   for(int a=0;n+(a>0)+2*a<=30;a++){
      d.mul[x]=a;
      singles(i&(i-1),n+(a>0)+2*a,t+a,max(md,2+2*a),max(mr,a),nh+(a>0));
   }
}
// Distribute sides at the paired horizontals.
void paired(int i,int n,int t,int md,int mr){
    if(n>30)return;
    if(i==2*f.q){
        // A side with both anchors already present adds one basis
        // and no new ray. Apply the bound only after those choices.
        if(t+30-n<max(12,9+f.q))return;
        singles(f.ordinary,n,t,md,mr,0);return;
    }
    int av=f.anchors[i]&~d.same;
    for(int both=av;;both=(both-1)&av) {
       if(!both||(cnt(both)==2&&((both>>2)&both))){
          int rest=av^both;
          for(int one=rest;;one=(one-1)&rest){
             for(int a=0;n+cnt(one)+2*a<=30;a++){
                Line h={both,one,a};d.h[i]=h;
                // On both lines test for a private horizontal with
                // no extra, or one with no extra and at most one
                // shared mate. Test the lines together since each
                // contributes to the other's count of shared mates.
                if(i&1){
                   bool fail=false;
                   for(int j:{i-1,i}){
                      int free=(f.anchors[j]&~d.same)&~(d.h[j].both|d.h[j].one);
                      int z=(f.q>1)+(d.h[j^1].count()>0)+cnt(d.h[j].both|d.h[j].one);
                      if(!free&&z<=1)fail=true;
                      if(!f.anchors[j]&&!d.h[j].count())fail=true;
                   }
                   if(fail)continue;
                }
                paired(i+1,n+h.newrays(),t+h.count(),max(md,2+cnt(av)+h.newrays()),max(mr,1+h.count()));
             }
             if(!one)break;
          }
       }
       if(!both)break;
    }
}
// Only the two positions of equal quadrant in a block of
// size five may represent a repeated ray.
void generate(){
    memset(&d,0,sizeof d);
    int D=f.repeated;
    for(int r=D;;r=(r-1)&D){
       d.same=r;
       if(cnt(r)<=2)paired(0,16-cnt(r)+2*f.q,5+f.q,2,1);
       if(!r)break;
    }
}

// Optional arguments are multiplicity, part index, number of parts.
// Without arguments check all multiplicities and all forms.
int main(int argc,char** argv){
#ifdef NDEBUG
    cerr<<"Run with assertions enabled.\n";
    return 1;
#endif
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==1||argc==2||argc==4);
    int q=argc>1?atoi(argv[1]):0;
    int part=argc==4?atoi(argv[2]):0;
    int total=argc==4?atoi(argv[3]):1;
    assert(0<=q&&q<=5&&0<=part&&part<total);
    int count[6]={};
    while(f.read()){
        int j=count[f.q]++;
        if((!q||f.q==q)&&j%total==part)generate();
    }
    assert(cin.eof());
    int expected[]={0,572,8114,58723,89233,50596};
    cerr<<"q p0 p1 p2 structural cycle Xzero Xone cones remaining nodes\n";
    for(int i=1;i<=5;i++){
        assert(count[i]==expected[i]);
        if(q&&q!=i)continue;
        cerr<<i;
        for(auto a:forms[i])cerr<<" "<<a;
        for(int j=1;j<=6;j++)cerr<<" "<<stages[i][j];
        cerr<<" "<<nodes[i]<<endl;
    }
}
#endif
