// 057zzah, 057zzai. Restore the horizontal neighbours of the distinguished ray.
// The inputs g and base specify a partial graph on the active rays.
// Finish all incidences except for possible further active edges.
constexpr Mask N=bit(25)-1;
constexpr int v=24;
struct Counts{
    uint64_t active=0,labels=0,placed=0,raw=0,protect=0,linear=0,phase=0,open=0;
    void print(){cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<" active "<<active<<" labels "<<labels<<" placed "<<placed<<" raw "<<raw<<" protect "<<protect<<" linear "<<linear<<" phase "<<phase<<" open "<<open<<endl;}
} st;
struct Frame{
    int n,d,r,k,t;
    Graph base{},g{};
    vector<Mask> pair,tri;
    Mask U,A[12]{},paired=0,old[12]{};
    int used[2]{},at[2]{},col[2]{},last[12]{};
    Graph avoid{};
    Mask candidates,covered=0,eligible=0;
    int cap[16]{};
    Frame(int r,int n,int k,int t,const Graph& base,const Graph& g,Mask candidates)
      :n(n),d(v-n),r(r),k(k),t(t),base(base),g(g),U(bit(n)-1),candidates(candidates){
        assert(d>=2*r);
        for(int i=0;i<n;i++){
            avoid[i]=g[i]|neighbours(g,g[i]);
            for(Mask a=base[i]&(bit(i)-1);a;a&=a-1){
                int j=first(a);
                Mask q=base[i]&base[j];
                if(!q){pair.push_back(bit(i)|bit(j));paired|=pair.back();}
                else if(q<bit(j))tri.push_back(bit(i)|bit(j)|q);
            }
        }
        assert(int(pair.size())==k&&int(tri.size())+k==t);
        at[0]=0;at[1]=2*r;col[0]=2*r;col[1]=d-2*r;
        st.active++;
        for(Mask a:tri)covered|=a;
        if(n==15&&r==4){
            for(int i=0;i<n;i++)cap[i]=8+int(size_of(base[i])>=7);
        }
        place(0);
    }
    // The first 2r labels are mates, the others unpaired.
    // These are lower bounds on their numbers of active neighbours.
    int floor(int i){return i<2*r?1:3;}
    // Assign the k pair contexts to horizontal labels. In each
    // of the two classes the used labels form an initial segment.
    void place(int p){
        int need=0;
        for(int i=0;i<d;i++)need+=max(floor(i),size_of(A[i]));
        if(need>n)return;
        if(p==k){
            if(used[1]!=col[1] || used[0]+used[1]<2)return;
            if(n==15)for(int i=2*r;i<d;i++){
                // Unpaired horizontals with one pair need a third contact.
                if(size_of(A[i])==2 && !(U&~(paired|neighbours(avoid,A[i]))))return;
            }
            Graph h=g;
            for(int i=0;i<d;i++){
                link(h,n+i,v);
                for(Mask a=A[i];a;a&=a-1)link(h,n+i,first(a));
            }
            if(!Search::strict(h,25))return;
            Linear sys;if(!sys.reduce(h,25))return;
            for(int i=0;i<d;i++){
                old[i]=A[i];
                int x=(i>=2*r);
                last[i]=!A[i]?at[x]+col[x]-1-i:0;
            }
            st.labels++;
            scatter(0,U&~paired,n-need);
            return;
        }
        Mask forbid=neighbours(avoid,pair[p]);
        for(int x=0;x<2;x++)for(int j=0;j<min(used[x]+1,col[x]);j++){
            int i=at[x]+j;
            if(A[i]&forbid)continue;
            bool next=(j==used[x]);
            if(next)used[x]++;
            A[i]|=pair[p];place(p+1);A[i]^=pair[p];
            if(next)used[x]--;
        }
    }
    // Add single contacts by subsets. Among labels still empty
    // in the same class, order the least active neighbours.
    void scatter(int step,Mask left,int slack){
        if(step==d){groups();return;}
        int i=n==15?(step+2*r)%d:step;
        Mask may=left&~neighbours(avoid,A[i]);
        if(!A[i] && last[i]+1<col[i>=2*r]-used[i>=2*r]){
            assert(i && !old[i-1] && A[i-1]);
            may&=~(bit(first(A[i-1])+1)-1);
        }
        if(!A[i]&&size_of(may)<=last[i])return;
        int need=max(0,floor(i)-size_of(A[i]));
        auto rec=[&](auto&& self,int k,Mask m,Mask S)->void {
            if(k>=need)scatter(step+1,left&~S,slack+need-k);
            if(k>=need+slack)return;
            for(;m;m&=m-1){
                int x=first(m);
                if(!A[i]&&size_of(m)<=last[i])break;
                A[i]|=bit(x);
                self(self,k+1,m&~avoid[x],S|bit(x));
                A[i]^=bit(x);
            }
        };
        rec(rec,0,may,0);
    }
    Mask legal[12]{};
    Graph full{};
    vector<Mask> all;
    // The group A[i] is now the full list of active neighbours.
    // Only the matching among horizontal mates remains undetermined.
    void groups(){
        ++st.placed;
        eligible=candidates;
        Mask required=0;
        if(n==15){
            Mask hit=0,high=0;
            bool low=true;
            for(int i=0;i<d;i++){
                hit|=A[i];
                if(i<2*r&&size_of(A[i])>2)low=false;
                if(size_of(A[i])+(i<2*r?2:1)>6)high|=bit(i);
                if(r==4&&size_of(old[i])/2+int(i<2*r)>=r+t-9)high|=bit(i);
            }
            for(int i=0;i<n;i++){
                int d=size_of(g[i])+int(bool(hit&bit(i)));
                if(r==4&&d>cap[i])return;
                if(d>6)eligible&=~g[i];
            }
            for(Mask a=high;a;a&=a-1)eligible&=~A[first(a)];
            if(size_of(eligible)<3)return;
            if(size_of(eligible)==3){
                if(high)return;
                // v now has to be forced. By 057zzh, losing a private
                // pair endpoint must let us set v to zero at low mates.
                if(low)for(int i=0;i<2*r;i++)if(old[i]&~covered)required|=bit(i);
            }
        }
        full=g;
        all=tri;
        bool can=true;
        for(int i=0;i<d;i++){
            link(full,n+i,v);
            for(Mask a=A[i];a;a&=a-1)link(full,n+i,first(a));
            for(Mask t:pair)if(t&A[i])all.push_back(t|bit(n+i));
            if(i<2*r){
                legal[i]=0;
                Mask z=neighbours(g,A[i]);
                for(int j=0;j<2*r;j++)if(j!=i && !(z&A[j])){
                    if(((required&bit(i))&&!old[j]) || ((required&bit(j))&&!old[i]))continue;
                    legal[i]|=bit(j);
                }
                if(!legal[i])can=false;
            }
        }
        if(!can)return;
        if(!Search::strict(full,25))return;
        Linear sys;if(!sys.reduce(full,25))return;
        match(bit(2*r)-1);
    }
    Mask opens[25]{},possibles=0;
    // Every selection that avoids even the possible extra edges is
    // a true colouring in every extension under consideration.
    bool protect(Mask y,Mask x){
        Mask q=0;
        for(Mask t:all)if(!(t&y)){
             Mask s=t&~x;
             if(!s)return true;
             if(!q||size_of(s)<size_of(q))q=s;
        }
        if(!q){
            possibles&=y;
            return size_of(y)>=6 && size_of(possibles)>=4;
        }
        for(Mask a=q;a;a&=a-1)if(!protect(y|(a&-a),x|opens[first(a)]))return false;
        return true;
    }
    // First use just the distance tests and try v zero.
    // Later test individual edges and branch on those left.
    bool protected_possible(bool strong=false,Graph ban=Graph{}){
        Graph test=full;
        possibles=eligible;
        for(int i=0;i<25;i++){
            opens[i]=full[i];
            if(size_of(full[i])>6)possibles&=~full[i];
            if(i<n){
                Mask m=neighbours(full,full[i]);
                Mask e=U&~(m|neighbours(full,m)|ban[i]);
                if(strong){
                    for(Mask a=e&~full[i];a;a&=a-1){
                        int j=first(a);
                        link(test,i,j);
                        Linear sys;
                        if(!Search::strict(test,25)||!sys.reduce(test,25))e&=~bit(j);
                        test[i]^=bit(j);test[j]^=bit(i);
                    }
                }
                opens[i]|=e;
            }
        }
        if(size_of(possibles)<3)return false;
        if(!strong)return protect(0,bit(v));
        possibles|=bit(v);
        if(!protect(0,0))return false;
        for(int i=0;i<n;i++)if(Mask a=opens[i]&~full[i]){
            int j=first(a);
            link(ban,i,j);
            if(protected_possible(true,ban))return true;
            link(full,i,j);
            bool ok=protected_possible(true,ban);
            full[i]^=bit(j);full[j]^=bit(i);
            return ok;
        }
        return true;
    }
    void match(Mask M){
        if(!M){
            st.raw++;
            if(!protected_possible())return;
            st.protect++;
            if(!Search::strict(full,25))return;
            Linear sys;if(!sys.reduce(full,25))return;
            st.linear++;
            Graph h{};
            for(int i=0;i<n;i++)h[i]=g[i];
            int b=n;
            for(int i=n;i<n+2*r;i++){
                int j=first(full[i]&~(U|bit(v)));
                if(i>j)continue;
                for(Mask a=full[i]&U;a;a&=a-1)link(h,b,first(a));
                for(Mask a=full[j]&U;a;a&=a-1)link(h,b+1,first(a));
                link(h,b,v);link(h,b+1,v);link(h,b,b+1);
                b+=2;
            }
            for(;b<v;b++){
                for(Mask a=full[b]&U;a;a&=a-1)link(h,b,first(a));
                link(h,b,v);
            }
            if(!PhaseOrder(h,n,r).possible())return;
            st.phase++;
            if(!protected_possible(true))return;
            st.open++;
            for(auto a:h)cout<<a<<" ";
            cout<<endl;
            return;
        }
        int i=-1,best=999;
        for(Mask a=M;a;a&=a-1){
            int j=first(a);
            int k=size_of(legal[j]&M);
            if(!k)return;
            if(k<best){best=k;i=j;}
        }
        for(Mask a=legal[i]&M;a;a&=a-1){
            int j=first(a);
            link(full,n+i,n+j);all.push_back(bit(n+i)|bit(n+j)|bit(v));
            match(M^bit(i)^bit(j));
            all.pop_back();full[n+i]^=bit(n+j);full[n+j]^=bit(n+i);
        }
    }
};
